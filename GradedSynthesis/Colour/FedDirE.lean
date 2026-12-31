import GradedSynthesis.Colour.FedDir

/-!
# The invocation with the live direction as one elementary circuit

`Colour.fedDirE` is the circuit `Colour.fedDirC` in the elementary gate set: the decoders of the
compact supply and of the call label are legalised, and so is the packed supply with its `2 s`
triples; the copies of the direction (CNOTs on two distinct wires), the coherent reversal
(controlled swaps on three distinct wires) and the time slots (`Round.colourS_counts`) are
elementary as they stand. Legalisation keeps the records, so `fedDirE` has the records of
`records_fedDirM`.

* `Colour.counts_supEA`: the elementary compact packed supply with `H` triples, with its Toffoli
  count and operation count (`Supply.Wires.counts_states_packed`).
* `Colour.counts_revB`: the reversal consists of `N` controlled swaps, one Toffoli gate and two
  CNOTs each, where `N = ⌊s/2⌋ · 2 · 3 · 2w` is the number of exchanged pairs (`card_LowB`).
* `Colour.counts_chainG`: a chain of placed elementary circuits is elementary, with the summed
  counts.
* `Colour.card_PCWA`, `Colour.card_PFWA`: the number of wires of the layouts with `H` triples.
* `Colour.fedDir_endpoint`: the records, elementarity, the worst-record Toffoli count and operation
  count, and the number of wires.
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 16384

namespace Graded

namespace Colour

open Prog SelLeaf Supply Bank Parity

/-! ### The elementary compact packed supply with `H` triples -/

section ElemA

variable {Lx g k M q bexp m K ah al Rb H : ℕ}

/-- **The elementary compact packed supply with `H` triples**: the decoders, the packed supply and
the decoders reversed, each legalised. -/
noncomputable def supEA
    (tabs : Fin H → Bits (Fin (Lx + g + k)) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin K))
    (encG : Bits (Fin g) ≃ Fin M) (enc : Bits (Fin k) ≃ Fin q × Fin q)
    (m' : Fin M → Fin (nEv q H) → Fin Rb × Fin Rb) (rt : Router Rb (nEv q H)) :
    Circ (PCWA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H) :=
  (Circ.legal (Circ.ofList
      (pDecSA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H encG enc))).seq
    ((Circ.legal (pCoreA tabs encG enc m' rt)).seq
      (Circ.legal (Circ.ofList
        (pDecSA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H encG enc).reverse)))

lemma recs_supEA
    (tabs : Fin H → Bits (Fin (Lx + g + k)) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin K))
    (encG : Bits (Fin g) ≃ Fin M) (enc : Bits (Fin k) ≃ Fin q × Fin q)
    (m' : Fin M → Fin (nEv q H) → Fin Rb × Fin Rb) (rt : Router Rb (nEv q H)) :
    (supEA (bexp := bexp) (m := m) tabs encG enc m' rt).recs =
      (pSupA (bexp := bexp) (m := m) tabs encG enc m' rt).recs := by
  simp only [supEA, pSupA, Circ.recs_seq, Circ.recs_legal]

/-- **Resources of the elementary compact packed supply with `H` triples**: elementary, with the
Toffoli and operation counts of the decoders (`2^n - 1` Toffoli gates and `2^{n+1} - 1` gates
each) and of the packed supply with its parent (`Supply.Wires.counts_states_packed` with `H`
triples and `(q² + 2q) H` events of width `w`, no Toffoli gates in the parent's correction). -/
theorem counts_supEA
    (tabs : Fin H → Bits (Fin (Lx + g + k)) → Bits (Fin ah) → Bits (Fin al) → Bits (Fin K))
    (encG : Bits (Fin g) ≃ Fin M) (enc : Bits (Fin k) ≃ Fin q × Fin q)
    (m' : Fin M → Fin (nEv q H) → Fin Rb × Fin Rb) (rt : Router Rb (nEv q H)) :
    (supEA (bexp := bexp) (m := m) tabs encG enc m' rt).Elem ∧
      (supEA (bexp := bexp) (m := m) tabs encG enc m' rt).tofCount ≤
        2 * ((2 ^ Lx - 1) + ((2 ^ g - 1) + (2 ^ k - 1))) +
          (2 * (H * (LeafCall.wd ah al K + LeafCall.wd ah al K) * (3 * (q * q) + 2 * q)) +
            2 * (2 * (LeafCall.wd ah al K * (2 * (rt.k * 2 ^ rt.k) + 3 * Rb)))) ∧
      (supEA (bexp := bexp) (m := m) tabs encG enc m' rt).opCount ≤
        3 * (2 * ((2 ^ (Lx + 1) - 1) + ((2 ^ (g + 1) - 1) + (2 ^ (k + 1) - 1))) +
          (H * 3 * (LeafCall.wd ah al K + LeafCall.wd ah al K) +
            2 * (6 * (q * q) + H * (LeafCall.wd ah al K + LeafCall.wd ah al K) *
              (3 * (q * q) + 2 * q)) +
            (2 * (2 * (nEv q H * LeafCall.wd ah al K) + 2 * (LeafCall.wd ah al K *
                (2 * nEv q H + 6 * (rt.k * 2 ^ rt.k) + 3 * Rb))) +
              2 * (BatchW.ancN rt.k Rb * M) +
              (3 * (Rb * LeafCall.wd ah al K + Rb * LeafCall.wd ah al K) +
                (Rb * LeafCall.wd ah al K + Rb * LeafCall.wd ah al K + 1) *
                  (2 * 2 ^ Lx + 1))))) := by
  have hdSt : ((pDecSA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H encG enc).map
      Gate.tof).sum = (2 ^ Lx - 1) + ((2 ^ g - 1) + (2 ^ k - 1)) := by
    simp only [pDecSA, List.map_append, List.sum_append, XorLk.tof_decoder]
  have hdSl : (pDecSA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H encG enc).length =
      (2 ^ (Lx + 1) - 1) + ((2 ^ (g + 1) - 1) + (2 ^ (k + 1) - 1)) := by
    simp only [pDecSA, List.length_append, Circ.length_decoder]
  have hT0 : ∀ s, ((pCorrA (bexp := bexp) (m := m) tabs encG enc m' rt s).map
      Gate.tof).sum ≤ 0 := by
    intro s
    rw [Nat.le_zero]
    apply List.sum_eq_zero
    intro n hn
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hn
    exact feedCorr_noT s x hx
  obtain ⟨-, -, he, hpt, hpo⟩ :=
    (pWA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H).counts_states_packed
      (oneTile (nEv q H) (LeafCall.wd ah al K) (wd_pos ah al K)) m' rt
      (qFA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H)
      (pRA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H) (pCorrA tabs encG enc m' rt)
      (fun s => length_feedCorr_le _ _ s) hT0 (fun s => Wires.feedCorr_noT' _ _ _ _ s)
  have hpt' : (Circ.legal (pCoreA (bexp := bexp) (m := m) tabs encG enc m' rt)).tofCount ≤
      2 * (H * (LeafCall.wd ah al K + LeafCall.wd ah al K) * (3 * (q * q) + 2 * q)) +
        (2 * (2 * (LeafCall.wd ah al K * (2 * (rt.k * 2 ^ rt.k) + 3 * Rb))) + 0) := hpt
  have hpo' : (Circ.legal (pCoreA (bexp := bexp) (m := m) tabs encG enc m' rt)).opCount ≤
      3 * (H * 3 * (LeafCall.wd ah al K + LeafCall.wd ah al K) +
        2 * (6 * (q * q) + H * (LeafCall.wd ah al K + LeafCall.wd ah al K) *
          (3 * (q * q) + 2 * q)) +
        (2 * (2 * (nEv q H * LeafCall.wd ah al K) + 2 * (LeafCall.wd ah al K *
            (2 * nEv q H + 6 * (rt.k * 2 ^ rt.k) + 3 * Rb))) +
          2 * (BatchW.ancN rt.k Rb * M) +
          (3 * (Rb * LeafCall.wd ah al K + Rb * LeafCall.wd ah al K) +
            (Rb * LeafCall.wd ah al K + Rb * LeafCall.wd ah al K + 1) * (2 * 2 ^ Lx + 1)))) :=
    hpo
  have hSN : (Circ.ofList
      (pDecSA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H encG enc)).NoT ∧
      (Circ.ofList
        (pDecSA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H encG enc).reverse).NoT :=
    ⟨Circ.noT_ofList fun y hy => (pDecS_classicalA encG enc y hy).noT,
      Circ.noT_ofList fun y hy => (pDecS_classicalA encG enc y (List.mem_reverse.1 hy)).noT⟩
  have t1 := Circ.tofCount_legal_le
    (Circ.ofList (pDecSA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H encG enc))
  have t2 := Circ.tofCount_legal_le
    (Circ.ofList (pDecSA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H encG enc).reverse)
  have o1 := Circ.opCount_legal_le
    (Circ.ofList (pDecSA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H encG enc))
  have o2 := Circ.opCount_legal_le
    (Circ.ofList (pDecSA Lx g k M q bexp m K ah al Rb (BatchW.ancN rt.k Rb) H encG enc).reverse)
  simp only [Circ.tofCount_ofList, Circ.opCount_ofList, List.map_reverse, List.sum_reverse,
    List.length_reverse, hdSt, hdSl] at t1 t2 o1 o2
  refine ⟨?_, ?_, ?_⟩
  · unfold supEA
    exact (Circ.elem_legal hSN.1).seq (he.seq (Circ.elem_legal hSN.2))
  · unfold supEA
    simp only [Circ.tofCount_seq]
    omega
  · unfold supEA
    simp only [Circ.opCount_seq]
    omega

end ElemA

/-! ### Controlled swaps and the copy of the direction -/

section Swap

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A list of controlled swaps has one Toffoli gate per pair. -/
lemma tof_cswapL (c : ι) (L : List (ι × ι)) :
    ((Node.cswapL c L).map Gate.tof).sum = L.length := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    simp only [Node.cswapL, List.flatMap_cons, List.map_append, List.sum_append] at ih ⊢
    rw [ih]
    simp only [Node.cswap, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Gate.tof,
      List.length_cons]
    omega

/-- **Controlled swaps of pairs of distinct wires, off the control, are elementary.** -/
lemma elem_cswapL (c : ι) (L : List (ι × ι)) (hL : ∀ p ∈ L, p.1 ≠ p.2 ∧ c ≠ p.1 ∧ c ≠ p.2) :
    ∀ g' ∈ Node.cswapL c L, g'.Elem := by
  intro g' hg
  simp only [Node.cswapL, Node.cswap, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
    or_false] at hg
  obtain ⟨p, hp, hg⟩ := hg
  obtain ⟨h1, h2, h3⟩ := hL p hp
  rcases hg with rfl | rfl | rfl
  · exact Ne.symm h1
  · exact ⟨h2, h3, h1⟩
  · exact Ne.symm h1

end Swap

section Rev

variable {Lx g k M q bexp m K h j Rb nA s H : ℕ}

/-- **The number of exchanged bits**: the `⌊s/2⌋` colours `i` with `i < s - 1 - i`, each with two
roles, three calls and `2w` bits. -/
theorem card_LowB (s w : ℕ) : Fintype.card (LowB s w) = s / 2 * (2 * (3 * (w + w))) := by
  have e1 : Fintype.card (LowB s w) =
      Fintype.card ({i : Fin s // i.val < i.rev.val} × (Bool × Fin 3 × Fin (w + w))) :=
    Fintype.card_congr (Equiv.prodSubtypeFstEquivSubtypeProd
      (p := fun i : Fin s => i.val < i.rev.val))
  have e2 : Fintype.card {i : Fin s // i.val < i.rev.val} = s / 2 := by
    rw [← Fintype.card_fin (s / 2)]
    refine Fintype.card_congr
      { toFun := fun i => ⟨i.1.val, ?_⟩
        invFun := fun j => ⟨⟨j.val, ?_⟩, ?_⟩
        left_inv := fun i => rfl
        right_inv := fun j => rfl }
    · have h1 := i.2
      simp only [Fin.val_rev] at h1
      omega
    · have h1 := j.isLt
      omega
    · have h1 := j.isLt
      simp only [Fin.val_rev]
      omega
  rw [e1, Fintype.card_prod, e2, Fintype.card_prod, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_fin, Fintype.card_fin]

/-- At most `s · 2 · 3 · 2w` bits are exchanged. -/
lemma card_LowB_le (s w : ℕ) : Fintype.card (LowB s w) ≤ s * (2 * (3 * (w + w))) := by
  rw [card_LowB]
  exact Nat.mul_le_mul_right _ (Nat.div_le_self s 2)

/-- **One exchanged pair per bit of the first half of the bundles.** -/
lemma length_pairsB : (pairsB Lx g k M q bexp m K h j Rb nA s).length =
    Fintype.card (LowB s (LeafCall.wd (hiA h j bexp) (loA h j bexp) K)) := by
  rw [pairsB, List.length_map, Finset.length_toList, Finset.card_univ]

/-- **The reversal has three gates per exchanged pair.** -/
lemma length_revB (cw : PFS Lx g k M q bexp m K h j Rb nA s) :
    (revB Lx g k M q bexp m K h j Rb nA s cw).length =
      3 * Fintype.card (LowB s (LeafCall.wd (hiA h j bexp) (loA h j bexp) K)) := by
  rw [revB, Node.length_cswapL, length_pairsB]

/-- **The reversal has one Toffoli gate per exchanged pair.** -/
lemma tof_revB (cw : PFS Lx g k M q bexp m K h j Rb nA s) :
    ((revB Lx g k M q bexp m K h j Rb nA s cw).map Gate.tof).sum =
      Fintype.card (LowB s (LeafCall.wd (hiA h j bexp) (loA h j bexp) K)) := by
  rw [revB, tof_cswapL, length_pairsB]

/-- **The reversal is elementary** when its control is not a slot wire. -/
lemma elem_revB (cw : PFS Lx g k M q bexp m K h j Rb nA s)
    (hcw : ∀ x, ySB Lx g k M q bexp m K h j Rb nA s x ≠ cw) :
    ∀ g' ∈ revB Lx g k M q bexp m K h j Rb nA s cw, g'.Elem := by
  refine elem_cswapL cw _ fun p hp => ?_
  simp only [pairsB, List.mem_map] at hp
  obtain ⟨x, -, rfl⟩ := hp
  exact ⟨low_ne_rev x x, fun h' => hcw _ h'.symm, fun h' => hcw _ h'.symm⟩

/-- **Resources of the reversal**: elementary, with `⌊s/2⌋ · 2 · 3 · 2w` Toffoli gates and three
times as many gates. -/
theorem counts_revB (cw : PFS Lx g k M q bexp m K h j Rb nA s)
    (hcw : ∀ x, ySB Lx g k M q bexp m K h j Rb nA s x ≠ cw) :
    (Circ.ofList (revB Lx g k M q bexp m K h j Rb nA s cw)).Elem ∧
      (Circ.ofList (revB Lx g k M q bexp m K h j Rb nA s cw)).tofCount =
        s / 2 * (2 * (3 * (LeafCall.wd (hiA h j bexp) (loA h j bexp) K +
          LeafCall.wd (hiA h j bexp) (loA h j bexp) K))) ∧
      (Circ.ofList (revB Lx g k M q bexp m K h j Rb nA s cw)).opCount =
        3 * (s / 2 * (2 * (3 * (LeafCall.wd (hiA h j bexp) (loA h j bexp) K +
          LeafCall.wd (hiA h j bexp) (loA h j bexp) K)))) :=
  ⟨Circ.elem_ofList (elem_revB cw hcw),
    by rw [Circ.tofCount_ofList, tof_revB, card_LowB],
    by rw [Circ.opCount_ofList, length_revB, card_LowB]⟩

/-- **The copy of the direction is one CNOT on two distinct wires.** -/
theorem counts_cpyG (kD : Fin (Lx + g + k)) :
    (Circ.ofList (cpyG Lx g k M q bexp m K h j Rb nA H kD)).Elem ∧
      (Circ.ofList (cpyG Lx g k M q bexp m K h j Rb nA H kD)).tofCount = 0 ∧
      (Circ.ofList (cpyG Lx g k M q bexp m K h j Rb nA H kD)).opCount = 1 := by
  refine ⟨Circ.elem_ofList fun g' hg => ?_, rfl, rfl⟩
  simp only [cpyG, List.mem_singleton] at hg
  subst hg
  exact dirA_ne_cLA kD

/-- **The number of wires of the packed layout with `H` triples**: the supply's registers other
than its label (entry indicators, flags, the `3H` destination pairs and the `(q² + 2q) H` stored
registers), the call label, the group indicators, the bank's own wires (tile ports of the
`(q² + 2q) H` events, two banks, routing ancillas), the parent register, the parent's correction
workspace, the shared wires of the calls and the modes and addresses of the three calls. -/
theorem card_PCWA (Lx g k M q bexp m K ah al Rb nA H : ℕ) :
    Fintype.card (PCWA Lx g k M q bexp m K ah al Rb nA H) =
      (3 * (q * q) + 2 * q + H * 3 * (LeafCall.wd ah al K + LeafCall.wd ah al K) +
          H * (q * q + (q + q)) * (LeafCall.wd ah al K + LeafCall.wd ah al K)) +
        (Lx + g + k) + M +
        (nEv q H * LeafCall.wd ah al K + nEv q H * LeafCall.wd ah al K +
          Rb * LeafCall.wd ah al K + Rb * LeafCall.wd ah al K + nA) +
        (Rb * LeafCall.wd ah al K + Rb * LeafCall.wd ah al K) + (2 ^ Lx + 1) +
        (K + Fintype.card (Micro.QL bexp m) + Micro.tL bexp m K + (2 ^ (Lx + g + k) + 1) +
          LeafCall.wd ah al K + LeafCall.wd ah al K + 2 ^ al) +
        3 * (2 + ah + al) := by
  simp only [PCWA, RegNL, PkS, ShW, OwnW, CcP, Enc, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fun, Fintype.card_bool, Fintype.card_unit]
  ring

/-- **The number of wires of the joint layout with `H` triples**: the packed layout with `H`
triples (`card_PCWA`) and the colours' own `41 + 3h + n_W` wires. -/
theorem card_PFWA (Lx g k M q bexp m K h j Rb nA H : ℕ) :
    Fintype.card (PFWA Lx g k M q bexp m K h j Rb nA H) =
      Fintype.card (PCWA Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA H) +
        (41 + 3 * h + nW h j m) := by
  rw [Fintype.card_sum]
  congr 1
  simp only [XCW, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
  ring

end Rev

/-! ### Chains of placed elementary circuits -/

section ChainE

open Round Depth

variable {l Lx g k M q h j Rb nA H s : ℕ}

/-- **Resources of a chain of placed circuits**: if every circuit is elementary with at most `T₁`
Toffoli gates and `O₁` operations on every record, the chain of a list `cs` is elementary with at
most `|cs| T₁` Toffoli gates and `|cs| O₁` operations. -/
theorem counts_chainG (tr : Fin s → Bool → Fin H) (htr : ∀ i, Function.Injective (tr i))
    (circ : Fin s → Circ (CWl l (Lx + g + k) h j)) {T₁ O₁ : ℕ}
    (hc : ∀ i, (circ i).Elem ∧ (circ i).tofCount ≤ T₁ ∧ (circ i).opCount ≤ O₁)
    (cs : List (Fin s)) :
    (chainG M q Rb nA tr circ cs).Elem ∧
      (chainG M q Rb nA tr circ cs).tofCount ≤ cs.length * T₁ ∧
      (chainG M q Rb nA tr circ cs).opCount ≤ cs.length * O₁ := by
  induction cs with
  | nil => exact ⟨trivial, Nat.zero_le _, Nat.zero_le _⟩
  | cons i cs ih =>
    obtain ⟨e₁, t₁, o₁⟩ := hc i
    obtain ⟨e, t, o⟩ := ih
    refine ⟨(e₁.map (pfC_injectiveA (htr i))).seq e, ?_, ?_⟩
    · rw [chainG, Circ.tofCount_seq, Circ.tofCount_map, List.length_cons, add_one_mul]
      omega
    · rw [chainG, Circ.opCount_seq, Circ.opCount_map, List.length_cons, add_one_mul]
      omega

/-- **Resources of the time slots of an invocation**: `s` slot circuits (`Round.colourS_counts`),
each placed on its two triples. -/
theorem counts_chainS (t : Fin s → Fin h → Bool)
    (kids : Bits (Fin (Lx + g + k)) → Bits (FW h j) → Bits (FW h j) → Bits (Fin (KL l)))
    (kD : Fin (Lx + g + k)) :
    (chainG M q Rb nA (trB s)
        (fun i => colourS l (Lx + g + k) h j (t i) (t i.rev) kD (tabS (t i) (t i.rev) kD kids))
        (List.finRange s)).Elem ∧
      (chainG M q Rb nA (trB s)
        (fun i => colourS l (Lx + g + k) h j (t i) (t i.rev) kD (tabS (t i) (t i.rev) kD kids))
        (List.finRange s)).tofCount ≤
        s * (2 * h + (3 * (12 * LeafCall.wd (hiA h j (bexp l)) (loA h j (bexp l)) (KL l) +
          leafT l) + gatesC h j (nW h j (gridExp l)))) ∧
      (chainG M q Rb nA (trB s)
        (fun i => colourS l (Lx + g + k) h j (t i) (t i.rev) kD (tabS (t i) (t i.rev) kD kids))
        (List.finRange s)).opCount ≤
        s * (2 * h + (3 * (6 * (18 * LeafCall.wd (hiA h j (bexp l)) (loA h j (bexp l)) (KL l) +
          (LeafCall.wd (hiA h j (bexp l)) (loA h j (bexp l)) (KL l) +
            LeafCall.wd (hiA h j (bexp l)) (loA h j (bexp l)) (KL l) + 1) *
            (2 * 2 ^ (Lx + g + k) + 1)) + 3 * leafT l) + 3 * gatesC h j (nW h j (gridExp l)))) := by
  have hinj : ∀ i, Function.Injective (trB s i) := fun i b b' hb => (trB_inj i b i b' hb).2
  have hc := counts_chainG (M := M) (q := q) (Rb := Rb) (nA := nA) (trB s) hinj
    (fun i => colourS l (Lx + g + k) h j (t i) (t i.rev) kD (tabS (t i) (t i.rev) kD kids))
    (fun i => colourS_counts (l := l) (L := Lx + g + k) (t i) (t i.rev) kD
      (tabS (t i) (t i.rev) kD kids)) (List.finRange s)
  rwa [List.length_finRange] at hc

end ChainE

/-! ### The invocation with the live direction, elementary -/

section DirE

open Round Depth

variable {l Lx g k M q h j Rb nA s : ℕ}

variable (l M q h j Rb nA) in
/-- **The elementary time slots of an invocation after the supply**: the reversal of the bundles
controlled by the label bit `kD`, the decoder of the call label (legalised), the time slots in
order and the decoder reversed (legalised). -/
noncomputable def revCoreE (t : Fin s → Fin h → Bool)
    (kids : Bits (Fin (Lx + g + k)) → Bits (FW h j) → Bits (FW h j) → Bits (Fin (KL l)))
    (kD : Fin (Lx + g + k)) :
    Circ (PFWA Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA (2 * s)) :=
  (Circ.ofList (revB Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA s
      (Sum.inl (cLA Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l)) (loA h j (bexp l)) Rb
        nA (2 * s) kD)))).seq
    ((Circ.legal (Circ.ofList
        (fDecA Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA (2 * s)))).seq
      ((chainG M q Rb nA (trB s)
        (fun i => colourS l (Lx + g + k) h j (t i) (t i.rev) kD (tabS (t i) (t i.rev) kD kids))
        (List.finRange s)).seq
        (Circ.legal (Circ.ofList
          (fDecA Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA (2 * s)).reverse))))

lemma recs_revCoreE (t : Fin s → Fin h → Bool)
    (kids : Bits (Fin (Lx + g + k)) → Bits (FW h j) → Bits (FW h j) → Bits (Fin (KL l)))
    (kD : Fin (Lx + g + k)) :
    (revCoreE l M q h j Rb nA t kids kD).recs = (revCoreC l M q h j Rb nA t kids kD).recs := by
  simp only [revCoreE, revCoreC, Circ.recs_seq, Circ.recs_legal]

variable (l M q h j Rb) in
/-- **The elementary circuit of one packed parent supplying all colours of an invocation, with
the live direction**: the elementary compact packed supply of the colours' forward tables on
`2 s` triples, the copy of the direction onto the label wire `kD`, the elementary time slots and
the erasure of the copy. -/
noncomputable def fedDirE (t : Fin s → Fin h → Bool)
    (kids : Bits (Fin (Lx + g + k)) → Bits (FW h j) → Bits (FW h j) → Bits (Fin (KL l)))
    (kD : Fin (Lx + g + k)) (encG : Bits (Fin g) ≃ Fin M) (enc : Bits (Fin k) ≃ Fin q × Fin q)
    (m' : Fin M → Fin (nEv q (2 * s)) → Fin Rb × Fin Rb) (rt : Router Rb (nEv q (2 * s))) :
    Circ (PFWA Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb (BatchW.ancN rt.k Rb) (2 * s)) :=
  ((supEA (tabB (tabF t kids)) encG enc m' rt).map Sum.inl).seq
    ((Circ.ofList (cpyG Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb (BatchW.ancN rt.k Rb) (2 * s)
      kD)).seq
      ((revCoreE l M q h j Rb (BatchW.ancN rt.k Rb) t kids kD).seq
        (Circ.ofList (cpyG Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb (BatchW.ancN rt.k Rb)
          (2 * s) kD))))

lemma recs_fedDirE (t : Fin s → Fin h → Bool)
    (kids : Bits (Fin (Lx + g + k)) → Bits (FW h j) → Bits (FW h j) → Bits (Fin (KL l)))
    (kD : Fin (Lx + g + k)) (encG : Bits (Fin g) ≃ Fin M) (enc : Bits (Fin k) ≃ Fin q × Fin q)
    (m' : Fin M → Fin (nEv q (2 * s)) → Fin Rb × Fin Rb) (rt : Router Rb (nEv q (2 * s))) :
    (fedDirE l M q h j Rb t kids kD encG enc m' rt).recs =
      (fedDirC l M q h j Rb t kids kD encG enc m' rt).recs := by
  simp only [fedDirE, fedDirC, Circ.recs_seq, Circ.recs_map Sum.inl_injective, recs_supEA,
    recs_revCoreE]

/-- **One packed parent supplying all colours of an invocation, with the live direction, as one
elementary circuit.** If the child family does not read the label bit `kD`, then on inputs whose
rows satisfy the supply's conditions and `SlotCond` and have a clean label wire `kD`, the circuit
takes the parent's pending state to the time slots' colour operations selected by the direction
wire (slot `i` applies colour `t i` forward and `t i.rev` in the adjoint; slot `0` first), with
the records `teleWeights (R w + 6 s w)`. It is elementary; its worst-record Toffoli count is at
most that of the compact packed supply with `2 s` triples, of the decoder of the call label and
its reversal, of the `⌊s/2⌋ · 12 w` controlled swaps of the reversal and of the `s` time slots
(the two CNOTs of the copy have none), and its operation count at most the corresponding sum with
the two CNOTs; it acts on the stated number of wires. -/
theorem fedDir_endpoint (F : SeedFamily l) (hl : 4095 ≤ l) (t : Fin s → Fin h → Bool)
    (kids : Bits (Fin (Lx + g + k)) → Bits (FW h j) → Bits (FW h j) → Bits (Fin (KL l)))
    (kD : Fin (Lx + g + k))
    (hkids : ∀ lb lb' : Bits (Fin (Lx + g + k)), (∀ i, i ≠ kD → lb i = lb' i) → kids lb = kids lb')
    (encG : Bits (Fin g) ≃ Fin M) (enc : Bits (Fin k) ≃ Fin q × Fin q)
    (m' : Fin M → Fin (nEv q (2 * s)) → Fin Rb × Fin Rb) (hm : IsBank m')
    (rt : Router Rb (nEv q (2 * s))) (hrt : BatchW.Tests m' rt)
    {Kc : Type*} [Fintype Kc] [DecidableEq Kc]
    {E₀ : Matrix (Bits (PFWA Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb (BatchW.ancN rt.k Rb)
      (2 * s))) Kc ℂ}
    (hE : ∀ z k', E₀ z k' ≠ 0 → SupCond rt z ∧ SlotCond (l := l) s z ∧
      z (Sum.inl (cLA Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l)) (loA h j (bexp l))
        Rb (BatchW.ancN rt.k Rb) (2 * s) kD)) = false) :
    RecordsAre (fedDirE l M q h j Rb t kids kD encG enc m' rt)
      (parentIn M q Rb t kids encG enc m' rt * E₀)
      (slotOpsM M q Rb (BatchW.ancN rt.k Rb) F hl t kids * E₀)
      1 (teleWeights (Rb * LeafCall.wd (hiA h j (bexp l)) (loA h j (bexp l)) (KL l) +
        6 * LeafCall.wd (hiA h j (bexp l)) (loA h j (bexp l)) (KL l) * s)) ∧
    (fedDirE l M q h j Rb t kids kD encG enc m' rt).Elem ∧
    (fedDirE l M q h j Rb t kids kD encG enc m' rt).tofCount ≤
      (2 * ((2 ^ Lx - 1) + ((2 ^ g - 1) + (2 ^ k - 1))) +
        (2 * (2 * s * (LeafCall.wd (hiA h j (bexp l)) (loA h j (bexp l)) (KL l) +
            LeafCall.wd (hiA h j (bexp l)) (loA h j (bexp l)) (KL l)) * (3 * (q * q) + 2 * q)) +
          2 * (2 * (LeafCall.wd (hiA h j (bexp l)) (loA h j (bexp l)) (KL l) *
            (2 * (rt.k * 2 ^ rt.k) + 3 * Rb))))) +
      2 * (2 ^ (Lx + g + k) - 1) +
      s / 2 * (2 * (3 * (LeafCall.wd (hiA h j (bexp l)) (loA h j (bexp l)) (KL l) +
        LeafCall.wd (hiA h j (bexp l)) (loA h j (bexp l)) (KL l)))) +
      s * (2 * h + (3 * (12 * LeafCall.wd (hiA h j (bexp l)) (loA h j (bexp l)) (KL l) +
        leafT l) + gatesC h j (nW h j (gridExp l)))) ∧
    (fedDirE l M q h j Rb t kids kD encG enc m' rt).opCount ≤
      3 * (2 * ((2 ^ (Lx + 1) - 1) + ((2 ^ (g + 1) - 1) + (2 ^ (k + 1) - 1))) +
        (2 * s * 3 * (LeafCall.wd (hiA h j (bexp l)) (loA h j (bexp l)) (KL l) +
            LeafCall.wd (hiA h j (bexp l)) (loA h j (bexp l)) (KL l)) +
          2 * (6 * (q * q) + 2 * s * (LeafCall.wd (hiA h j (bexp l)) (loA h j (bexp l)) (KL l) +
            LeafCall.wd (hiA h j (bexp l)) (loA h j (bexp l)) (KL l)) * (3 * (q * q) + 2 * q)) +
          (2 * (2 * (nEv q (2 * s) * LeafCall.wd (hiA h j (bexp l)) (loA h j (bexp l)) (KL l)) +
              2 * (LeafCall.wd (hiA h j (bexp l)) (loA h j (bexp l)) (KL l) *
                (2 * nEv q (2 * s) + 6 * (rt.k * 2 ^ rt.k) + 3 * Rb))) +
            2 * (BatchW.ancN rt.k Rb * M) +
            (3 * (Rb * LeafCall.wd (hiA h j (bexp l)) (loA h j (bexp l)) (KL l) +
                Rb * LeafCall.wd (hiA h j (bexp l)) (loA h j (bexp l)) (KL l)) +
              (Rb * LeafCall.wd (hiA h j (bexp l)) (loA h j (bexp l)) (KL l) +
                Rb * LeafCall.wd (hiA h j (bexp l)) (loA h j (bexp l)) (KL l) + 1) *
                (2 * 2 ^ Lx + 1))))) +
      2 +
      3 * (2 * (2 ^ (Lx + g + k + 1) - 1)) +
      3 * (s / 2 * (2 * (3 * (LeafCall.wd (hiA h j (bexp l)) (loA h j (bexp l)) (KL l) +
        LeafCall.wd (hiA h j (bexp l)) (loA h j (bexp l)) (KL l))))) +
      s * (2 * h + (3 * (6 * (18 * LeafCall.wd (hiA h j (bexp l)) (loA h j (bexp l)) (KL l) +
          (LeafCall.wd (hiA h j (bexp l)) (loA h j (bexp l)) (KL l) +
            LeafCall.wd (hiA h j (bexp l)) (loA h j (bexp l)) (KL l) + 1) *
            (2 * 2 ^ (Lx + g + k) + 1)) + 3 * leafT l) + 3 * gatesC h j (nW h j (gridExp l)))) ∧
    Fintype.card (PFWA Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb (BatchW.ancN rt.k Rb)
        (2 * s)) =
      Fintype.card (PCWA Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l))
        (loA h j (bexp l)) Rb (BatchW.ancN rt.k Rb) (2 * s)) +
        (41 + 3 * h + nW h j (gridExp l)) := by
  obtain ⟨se, st, so⟩ := counts_supEA (bexp := bexp l) (m := gridExp l) (tabB (tabF t kids)) encG
    enc m' rt
  obtain ⟨ce, ct, co⟩ := counts_chainS (M := M) (q := q) (Rb := Rb) (nA := BatchW.ancN rt.k Rb)
    t kids kD
  have hcw : ∀ x, ySB Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb (BatchW.ancN rt.k Rb) s x ≠
      Sum.inl (cLA Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l)) (loA h j (bexp l)) Rb
        (BatchW.ancN rt.k Rb) (2 * s) kD) := by
    intro x hx
    simp [ySB, cLA, Wires.yW] at hx
  obtain ⟨re, rtc, roc⟩ := counts_revB _ hcw
  obtain ⟨pe, ptc, poc⟩ := counts_cpyG (Lx := Lx) (g := g) (k := k) (M := M) (q := q)
    (bexp := bexp l) (m := gridExp l) (K := KL l) (h := h) (j := j) (Rb := Rb)
    (nA := BatchW.ancN rt.k Rb) (H := 2 * s) kD
  have hdt : ((fDecA Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb (BatchW.ancN rt.k Rb)
      (2 * s)).map Gate.tof).sum = 2 ^ (Lx + g + k) - 1 := XorLk.tof_decoder _ _ _
  have hdl : (fDecA Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb (BatchW.ancN rt.k Rb)
      (2 * s)).length = 2 ^ (Lx + g + k + 1) - 1 := Circ.length_decoder _ _ _
  have hN1 : (Circ.ofList (fDecA Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb
      (BatchW.ancN rt.k Rb) (2 * s))).NoT :=
    Circ.noT_ofList fun y hy => (fDec_classicalA y hy).noT
  have hN2 : (Circ.ofList (fDecA Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb
      (BatchW.ancN rt.k Rb) (2 * s)).reverse).NoT :=
    Circ.noT_ofList fun y hy => (fDec_classicalA y (List.mem_reverse.1 hy)).noT
  have t1 := Circ.tofCount_legal_le (Circ.ofList (fDecA Lx g k M q (bexp l) (gridExp l) (KL l) h j
    Rb (BatchW.ancN rt.k Rb) (2 * s)))
  have t2 := Circ.tofCount_legal_le (Circ.ofList (fDecA Lx g k M q (bexp l) (gridExp l) (KL l) h j
    Rb (BatchW.ancN rt.k Rb) (2 * s)).reverse)
  have o1 := Circ.opCount_legal_le (Circ.ofList (fDecA Lx g k M q (bexp l) (gridExp l) (KL l) h j
    Rb (BatchW.ancN rt.k Rb) (2 * s)))
  have o2 := Circ.opCount_legal_le (Circ.ofList (fDecA Lx g k M q (bexp l) (gridExp l) (KL l) h j
    Rb (BatchW.ancN rt.k Rb) (2 * s)).reverse)
  simp only [Circ.tofCount_ofList, Circ.opCount_ofList, List.map_reverse, List.sum_reverse,
    List.length_reverse, hdt, hdl] at t1 t2 o1 o2
  refine ⟨?_, ?_, ?_, ?_, card_PFWA _ _ _ _ _ _ _ _ _ _ _ _ _⟩
  · have hr := records_fedDirM F hl t kids kD hkids encG enc m' hm rt hrt hE
    unfold RecordsAre at hr ⊢
    rwa [recs_fedDirE]
  · unfold fedDirE revCoreE
    exact (se.map Sum.inl_injective).seq (pe.seq ((re.seq ((Circ.elem_legal hN1).seq
      (ce.seq (Circ.elem_legal hN2)))).seq pe))
  · unfold fedDirE revCoreE
    simp only [Circ.tofCount_seq, Circ.tofCount_map]
    omega
  · unfold fedDirE revCoreE
    simp only [Circ.opCount_seq, Circ.opCount_map]
    omega

end DirE

end Colour

end Graded
