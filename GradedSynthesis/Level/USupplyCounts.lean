import GradedSynthesis.Level.USupply

/-!
# Counts of the compact packed supply on an abstract layout (Sections 6.3, 6.4 and 7.3)

The resources of `Level.USup.pSupG`, the compact packed supply of `H` triples of width `w` with
`M` groups of `q × q` entries, a bank of `R` positions and routing data with `2^{k_r}` intermediate
positions, with an arbitrary correction of at most `B` gates of which at most `T` are Toffoli
gates.

* `counts_pSupG`: Toffoli gates: the decoders of the group and entry registers in both directions
  (`2((2^g - 1) + (2^k - 1))`), the flag reads of the copies in both directions
  (`2 · 2wH(3q² + 2q)`), the two scatters of the bank preparation in both directions
  (`2 · 2w(2k_r 2^{k_r} + 3R)`) and the correction (`T`). Operations: the decoders in both
  directions (`2((2^{g+1} - 1) + (2^{k+1} - 1))`), the Hadamards on the `3H` slots (`6Hw`), the
  flags and copies with their reversal, the copies into the tile ports and the scatters in both
  directions, the reads of the routing settings (`2 M N_a`), the consumption of the `2Rw` parent
  qubits and the correction (`B`).
* `noT_pSupG`, `elem_legal_pSupG`, `counts_legal_pSupG`: when the correction has no `T` gates,
  the elementary circuit `Circ.legal (pSupG …)` is elementary, with the same records
  (`RecordsAre.legal_iff`), no more Toffoli gates and at most three times the operations.
* `card_UReg`: the number of the supply's registers; `circOn_pSupG`, `wires_pSupG`: every gate and
  every measurement of the supply acts on the placed registers or on the correction's wires, and
  the placed registers occupy at most `card_UReg` wires (exactly that many for `ULay.ofEmb`);
  `wires_pSupG_card`: at most `card_UReg` wires besides those of the correction.
* `pSupG_endpoint`: the records, elementary gates, the Toffoli and operation counts and the wires
  of the one elementary circuit `Circ.legal (pSupG …)`.
-/

open Matrix

set_option linter.unusedSectionVars false

namespace Graded

namespace Level

namespace USup

open Supply Parity Bank

/-! ### The decoders -/

namespace ULay

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Lx M q H w Rb nA g k : ℕ}
  (L : ULay ι Lx M q H w Rb nA g k) (encG : Bits (Fin g) ≃ Fin M)
  (enc : Bits (Fin k) ≃ Fin q × Fin q)

/-- The Toffoli gates of the two decoders. -/
lemma tof_dec : ((L.dec encG enc).map Gate.tof).sum = (2 ^ g - 1) + (2 ^ k - 1) := by
  simp only [dec, List.map_append, List.sum_append, XorLk.tof_decoder]

/-- The gates of the two decoders. -/
lemma length_dec : (L.dec encG enc).length = (2 ^ (g + 1) - 1) + (2 ^ (k + 1) - 1) := by
  simp only [dec, List.length_append, Circ.length_decoder]

lemma noT_dec : ∀ x ∈ L.dec encG enc, x.NoT := fun x hx => (L.dec_classical encG enc x hx).noT

end ULay

/-! ### Toffoli and operation counts -/

section Counts

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Lx M q H w Rb g k : ℕ}

/-- **Counts of the compact packed supply**, for a correction of at most `B` gates of which at
most `T` are Toffoli gates. -/
theorem counts_pSupG (rt : Router Rb (nEv q H))
    (L : ULay ι Lx M q H w Rb (BatchW.ancN rt.k Rb) g k) (hw : 0 < w)
    (encG : Bits (Fin g) ≃ Fin M) (enc : Bits (Fin k) ≃ Fin q × Fin q)
    (m' : Fin M → Fin (nEv q H) → Fin Rb × Fin Rb)
    (corr : Bits (Fin (Rb * w + Rb * w)) → List (Gate ι))
    {B T : ℕ} (hB : ∀ s, (corr s).length ≤ B) (hT : ∀ s, ((corr s).map Gate.tof).sum ≤ T) :
    (pSupG rt L hw encG enc m' corr).tofCount ≤
        2 * ((2 ^ g - 1) + (2 ^ k - 1)) +
          (2 * (H * (w + w) * (3 * (q * q) + 2 * q)) +
            (2 * (2 * (w * (2 * (rt.k * 2 ^ rt.k) + 3 * Rb))) + T)) ∧
      (pSupG rt L hw encG enc m' corr).opCount ≤
        2 * ((2 ^ (g + 1) - 1) + (2 ^ (k + 1) - 1)) +
          (H * 3 * (w + w) + 2 * (6 * (q * q) + H * (w + w) * (3 * (q * q) + 2 * q)) +
            (2 * (2 * (nEv q H * w) + 2 * (w * (2 * nEv q H + 6 * (rt.k * 2 ^ rt.k) + 3 * Rb))) +
              2 * (BatchW.ancN rt.k Rb * M) + (3 * (Rb * w + Rb * w) + B))) := by
  obtain ⟨hpt, hpo⟩ := Wires.counts_packedFeed (oneTile (nEv q H) w hw) m' rt L.bk L.r corr hB hT
  obtain ⟨ht, ho, -⟩ := L.W.counts (packedFeed (oneTile (nEv q H) w hw) m' rt L.bk L.r corr)
  have hdt := L.tof_dec encG enc
  have hdl := L.length_dec encG enc
  unfold pSupG pCoreG
  simp only [Circ.tofCount_seq, Circ.opCount_seq, Circ.tofCount_ofList, Circ.opCount_ofList,
    List.map_reverse, List.sum_reverse, List.length_reverse, L.W.tof_hY, L.W.length_hY, ht, ho,
    hdt, hdl]
  constructor <;> omega

/-- The compact packed supply has no `T` gates when its correction has none. -/
lemma noT_pSupG (rt : Router Rb (nEv q H))
    (L : ULay ι Lx M q H w Rb (BatchW.ancN rt.k Rb) g k) (hw : 0 < w)
    (encG : Bits (Fin g) ≃ Fin M) (enc : Bits (Fin k) ≃ Fin q × Fin q)
    (m' : Fin M → Fin (nEv q H) → Fin Rb × Fin Rb)
    (corr : Bits (Fin (Rb * w + Rb * w)) → List (Gate ι)) (hN : ∀ s, ∀ x ∈ corr s, x.NoT) :
    (pSupG rt L hw encG enc m' corr).NoT := by
  have hYN : (Circ.ofList L.W.hY).NoT := Circ.noT_ofList fun x hx => by
    obtain ⟨v, rfl⟩ := L.W.hY_gates x hx
    trivial
  have hcN : (L.W.circ (packedFeed (oneTile (nEv q H) w hw) m' rt L.bk L.r corr)).NoT :=
    (Circ.noT_ofList fun x hx => (L.W.fwd_elem x hx).noT).seq
      ((Wires.noT_packedFeed _ m' rt L.bk L.r corr hN).seq
        (Circ.noT_ofList fun x hx => (L.W.fwd_elem x (List.mem_reverse.1 hx)).noT))
  exact (Circ.noT_ofList (L.noT_dec encG enc)).seq ((hYN.seq hcN).seq
    (Circ.noT_ofList fun x hx => L.noT_dec encG enc x (List.mem_reverse.1 hx)))

/-- **The elementary compact packed supply is elementary** when the correction has no `T`
gates. -/
theorem elem_legal_pSupG (rt : Router Rb (nEv q H))
    (L : ULay ι Lx M q H w Rb (BatchW.ancN rt.k Rb) g k) (hw : 0 < w)
    (encG : Bits (Fin g) ≃ Fin M) (enc : Bits (Fin k) ≃ Fin q × Fin q)
    (m' : Fin M → Fin (nEv q H) → Fin Rb × Fin Rb)
    (corr : Bits (Fin (Rb * w + Rb * w)) → List (Gate ι)) (hN : ∀ s, ∀ x ∈ corr s, x.NoT) :
    (Circ.legal (pSupG rt L hw encG enc m' corr)).Elem :=
  Circ.elem_legal (noT_pSupG rt L hw encG enc m' corr hN)

/-- **Counts of the elementary compact packed supply**: elementary, with the Toffoli count of
`counts_pSupG` and at most three times its operation count. -/
theorem counts_legal_pSupG (rt : Router Rb (nEv q H))
    (L : ULay ι Lx M q H w Rb (BatchW.ancN rt.k Rb) g k) (hw : 0 < w)
    (encG : Bits (Fin g) ≃ Fin M) (enc : Bits (Fin k) ≃ Fin q × Fin q)
    (m' : Fin M → Fin (nEv q H) → Fin Rb × Fin Rb)
    (corr : Bits (Fin (Rb * w + Rb * w)) → List (Gate ι))
    {B T : ℕ} (hB : ∀ s, (corr s).length ≤ B) (hT : ∀ s, ((corr s).map Gate.tof).sum ≤ T)
    (hN : ∀ s, ∀ x ∈ corr s, x.NoT) :
    (Circ.legal (pSupG rt L hw encG enc m' corr)).Elem ∧
      (Circ.legal (pSupG rt L hw encG enc m' corr)).tofCount ≤
        2 * ((2 ^ g - 1) + (2 ^ k - 1)) +
          (2 * (H * (w + w) * (3 * (q * q) + 2 * q)) +
            (2 * (2 * (w * (2 * (rt.k * 2 ^ rt.k) + 3 * Rb))) + T)) ∧
      (Circ.legal (pSupG rt L hw encG enc m' corr)).opCount ≤
        3 * (2 * ((2 ^ (g + 1) - 1) + (2 ^ (k + 1) - 1)) +
          (H * 3 * (w + w) + 2 * (6 * (q * q) + H * (w + w) * (3 * (q * q) + 2 * q)) +
            (2 * (2 * (nEv q H * w) + 2 * (w * (2 * nEv q H + 6 * (rt.k * 2 ^ rt.k) + 3 * Rb))) +
              2 * (BatchW.ancN rt.k Rb * M) + (3 * (Rb * w + Rb * w) + B)))) := by
  obtain ⟨ht, ho⟩ := counts_pSupG rt L hw encG enc m' corr hB hT
  exact ⟨elem_legal_pSupG rt L hw encG enc m' corr hN, (Circ.tofCount_legal_le _).trans ht,
    (Circ.opCount_legal_le _).trans (Nat.mul_le_mul_left 3 ho)⟩

end Counts

/-! ### The wires -/

/-- **The wires of a circuit lie in `U`**: every gate and every measured wire, on every branch. -/
def CircOn {ι : Type*} (U : ι → Prop) : Circ ι → Prop
  | .stop => True
  | .gate x c => (∀ v ∈ x.wires, U v) ∧ CircOn U c
  | .meas i c₀ c₁ => U i ∧ CircOn U c₀ ∧ CircOn U c₁

section On

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {U U' : ι → Prop}

lemma CircOn.mono (hU : ∀ v, U v → U' v) : ∀ {c : Circ ι}, CircOn U c → CircOn U' c
  | .stop, _ => trivial
  | .gate _ _, ⟨h1, h2⟩ => ⟨fun v hv => hU v (h1 v hv), CircOn.mono hU h2⟩
  | .meas _ _ _, ⟨h1, h2, h3⟩ => ⟨hU _ h1, CircOn.mono hU h2, CircOn.mono hU h3⟩

lemma CircOn.seq : ∀ {c d : Circ ι}, CircOn U c → CircOn U d → CircOn U (c.seq d)
  | .stop, _, _, hd => hd
  | .gate _ _, _, ⟨h1, h2⟩, hd => ⟨h1, CircOn.seq h2 hd⟩
  | .meas _ _ _, _, ⟨h1, h2, h3⟩, hd => ⟨h1, CircOn.seq h2 hd, CircOn.seq h3 hd⟩

lemma circOn_ofList : ∀ {gs : List (Gate ι)}, Circ.Frame gs U → CircOn U (Circ.ofList gs)
  | [], _ => trivial
  | _ :: _, h => ⟨h.head, circOn_ofList h.cons⟩

/-- The elementary form of a gate acts on wires of the gate. -/
lemma wires_legal (x : Gate ι) : ∀ y ∈ x.legal, ∀ v ∈ y.wires, v ∈ x.wires := by
  intro y hy v hv
  cases x with
  | cz a b =>
    simp only [Gate.legal] at hy
    split_ifs at hy
    · simp only [List.mem_singleton] at hy
      subst hy
      simp_all [Gate.wires]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl <;> simp_all [Gate.wires]
  | cnot c t =>
    simp only [Gate.legal] at hy
    split_ifs at hy
    · simp at hy
    · simp only [List.mem_singleton] at hy
      subst hy
      exact hv
  | toffoli c₁ c₂ t =>
    simp only [Gate.legal] at hy
    split_ifs at hy
    · simp at hy
    · simp only [List.mem_singleton] at hy
      subst hy
      simp_all [Gate.wires]
    · simp only [List.mem_singleton] at hy
      subst hy
      exact hv
  | _ =>
    simp only [Gate.legal, List.mem_singleton] at hy
    subst hy
    exact hv

/-- The elementary form of a circuit acts on the same wires. -/
lemma CircOn.legal : ∀ {c : Circ ι}, CircOn U c → CircOn U (Circ.legal c)
  | .stop, _ => trivial
  | .gate x _, ⟨h1, h2⟩ =>
    (circOn_ofList fun y hy v hv => h1 v (wires_legal x y hy v hv)).seq (CircOn.legal h2)
  | .meas _ _ _, ⟨h1, h2, h3⟩ => ⟨h1, CircOn.legal h2, CircOn.legal h3⟩

lemma circOn_measRegReset : ∀ (m : ℕ) (r : Fin m → ι) (c : Bits (Fin m) → Circ ι),
    (∀ i, U (r i)) → (∀ o, CircOn U (c o)) → CircOn U (Circ.measRegReset m r c)
  | 0, _, _, _, hc => hc _
  | m + 1, r, c, hr, hc =>
    ⟨hr 0, circOn_measRegReset m _ _ (fun i => hr i.succ) fun _ => hc _,
      fun v hv => by
        simp only [Gate.wires, List.mem_singleton] at hv
        exact hv ▸ hr 0,
      circOn_measRegReset m _ _ (fun i => hr i.succ) fun _ => hc _⟩

end On

namespace ULay

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Lx M q H w Rb nA g k : ℕ}
  (L : ULay ι Lx M q H w Rb nA g k)

/-- **The placement of all registers of the supply**: the supply's registers, the bank's scratch,
the parent register, the group register and the entry register. -/
def place : UReg Lx M q H w Rb nA g k → ι :=
  Sum.elim L.W.e (Sum.elim L.f (Sum.elim L.r (Sum.elim L.gB L.eB)))

/-- The wires of the supply's registers. -/
def Placed (v : ι) : Prop := ∃ x, L.place x = v

lemma placed_e (x : Reg (Lx + M) q H w) : L.Placed (L.W.e x) := ⟨.inl x, rfl⟩
lemma placed_f (s : PkS q H w Rb nA) : L.Placed (L.f s) := ⟨.inr (.inl s), rfl⟩
lemma placed_r (i : Fin (Rb * w + Rb * w)) : L.Placed (L.r i) := ⟨.inr (.inr (.inl i)), rfl⟩
lemma placed_gB (j : Fin g) : L.Placed (L.gB j) := ⟨.inr (.inr (.inr (.inl j))), rfl⟩
lemma placed_eB (j : Fin k) : L.Placed (L.eB j) := ⟨.inr (.inr (.inr (.inr j))), rfl⟩

lemma placed_bk (x : PkB M q H w Rb nA) : L.Placed (L.bk x) := by
  rcases L.bk_cases x with ⟨y, hy⟩ | ⟨s, hs⟩
  · rw [hy]; exact L.placed_e y
  · rw [hs]; exact L.placed_f s

/-- For a layout from one injective placement, the placement of all registers is that
placement. -/
lemma place_ofEmb (π : UReg Lx M q H w Rb nA g k → ι) (hπ : Function.Injective π) :
    (ofEmb π hπ).place = π := by
  funext x
  rcases x with x | s | i | j | j <;> rfl

end ULay

/-- **The number of the supply's registers**: the outer label and the group indicators, the
`q²` entry indicators, the `2q + 2q²` flags, the `3 · 2w` qubits of the three slots of each triple
and the `(q² + 2q) · 2w` qubits of its stored registers; the tile ports, the two banks and the
`N_a` routing ancillas of the bank; the `2Rw` qubits of the parent register; the `g + k` bits of
the group and entry registers. -/
theorem card_UReg (Lx M q H w Rb nA g k : ℕ) :
    Fintype.card (UReg Lx M q H w Rb nA g k) =
      (Lx + M + 3 * (q * q) + 2 * q + H * 3 * (w + w) + nEv q H * (w + w)) +
        (2 * (nEv q H * w) + 2 * (Rb * w) + nA) + (Rb * w + Rb * w) + g + k := by
  simp only [UReg, PkS, Reg, Enc, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

section Wires

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Lx M q H w Rb g k : ℕ}

/-- **The wires of the compact packed supply**: every gate and every measurement acts on the
supply's registers or on the wires of the correction. -/
theorem circOn_pSupG (rt : Router Rb (nEv q H))
    (L : ULay ι Lx M q H w Rb (BatchW.ancN rt.k Rb) g k) (hw : 0 < w)
    (encG : Bits (Fin g) ≃ Fin M) (enc : Bits (Fin k) ≃ Fin q × Fin q)
    (m' : Fin M → Fin (nEv q H) → Fin Rb × Fin Rb)
    (corr : Bits (Fin (Rb * w + Rb * w)) → List (Gate ι)) {Uc : ι → Prop}
    (hc : ∀ s, Circ.Frame (corr s) Uc) :
    CircOn (fun v => L.Placed v ∨ Uc v) (pSupG rt L hw encG enc m' corr) := by
  have hP : ∀ {gs : List (Gate ι)} {V : ι → Prop}, Circ.Frame gs V → (∀ v, V v → L.Placed v) →
      CircOn (fun v => L.Placed v ∨ Uc v) (Circ.ofList gs) := fun h hV =>
    circOn_ofList (h.mono fun v hv => Or.inl (hV v hv))
  have hdecV : ∀ v, ((∃ j, L.gB j = v) ∨ (∃ j, L.eB j = v) ∨ (∃ a, L.W.indG a = v) ∨
      ∃ p, L.W.pI p = v) → L.Placed v := by
    rintro v (⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨a, rfl⟩ | ⟨p, rfl⟩)
    · exact L.placed_gB j
    · exact L.placed_eB j
    · exact L.placed_e _
    · exact L.placed_e _
  have h1 := hP (L.dec_frame encG enc) hdecV
  have h2 := hP (L.dec_rev_frame encG enc) hdecV
  have h3 := hP L.W.frame_hY fun v ⟨c, d, β, h⟩ => h ▸ L.placed_e _
  have h4 := hP L.W.fwd_frame fun v ⟨a, h⟩ => h ▸ L.placed_e _
  have h5 := hP (L.W.fwd_frame.reverse) fun v ⟨a, h⟩ => h ▸ L.placed_e _
  have h6 := hP (Circ.frame_map_range L.bk (BatchW.pre (oneTile (nEv q H) w hw) m' rt))
    fun v ⟨x, h⟩ => h ▸ L.placed_bk x
  have h7 := hP (Circ.frame_map_range L.bk (BatchW.pre (oneTile (nEv q H) w hw) m' rt).reverse)
    fun v ⟨x, h⟩ => h ▸ L.placed_bk x
  have h8 := hP (Parity.frame_cxReg (BatchW.bankReg L.bk) L.r) fun v hv => by
    rcases hv with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · obtain ⟨x, hx⟩ := bankReg_mem L.bk i
      rw [hx]
      exact L.placed_bk x
    · exact L.placed_r i
  have h9 : CircOn (fun v => L.Placed v ∨ Uc v)
      (Circ.measRegReset (Rb * w + Rb * w) L.r fun s => Circ.ofList (corr s)) :=
    circOn_measRegReset _ _ _ (fun i => Or.inl (L.placed_r i))
      fun s => circOn_ofList ((hc s).mono fun v hv => Or.inr hv)
  unfold pSupG pCoreG Wires.circ packedFeed Circ.feedWith
  exact h1.seq ((h3.seq (h4.seq ((h6.seq ((h8.seq h9).seq h7)).seq h5))).seq h2)

/-- **The number of wires of the compact packed supply**: it acts on at most
`card (UReg …)` wires of its own (`card_UReg`), exactly that many for a layout from one injective
placement, and on the wires of the correction. -/
theorem wires_pSupG (rt : Router Rb (nEv q H))
    (L : ULay ι Lx M q H w Rb (BatchW.ancN rt.k Rb) g k) (hw : 0 < w)
    (encG : Bits (Fin g) ≃ Fin M) (enc : Bits (Fin k) ≃ Fin q × Fin q)
    (m' : Fin M → Fin (nEv q H) → Fin Rb × Fin Rb)
    (corr : Bits (Fin (Rb * w + Rb * w)) → List (Gate ι)) {Uc : ι → Prop}
    (hc : ∀ s, Circ.Frame (corr s) Uc) :
    CircOn (fun v => v ∈ Finset.univ.image L.place ∨ Uc v) (pSupG rt L hw encG enc m' corr) ∧
      (Finset.univ.image L.place).card ≤
        Fintype.card (UReg Lx M q H w Rb (BatchW.ancN rt.k Rb) g k) ∧
      (Function.Injective L.place → (Finset.univ.image L.place).card =
        Fintype.card (UReg Lx M q H w Rb (BatchW.ancN rt.k Rb) g k)) := by
  refine ⟨(circOn_pSupG rt L hw encG enc m' corr hc).mono fun v hv => ?_,
    Finset.card_image_le, fun hi => Finset.card_image_of_injective _ hi⟩
  rcases hv with ⟨x, hx⟩ | hv
  · exact Or.inl (Finset.mem_image.2 ⟨x, Finset.mem_univ _, hx⟩)
  · exact Or.inr hv

/-- **The number of wires of the compact packed supply with its correction**: if the correction
acts on the wires of a set `Sc`, the supply acts on at most `card (UReg …) + |Sc|` wires
(`card_UReg`). -/
theorem wires_pSupG_card (rt : Router Rb (nEv q H))
    (L : ULay ι Lx M q H w Rb (BatchW.ancN rt.k Rb) g k) (hw : 0 < w)
    (encG : Bits (Fin g) ≃ Fin M) (enc : Bits (Fin k) ≃ Fin q × Fin q)
    (m' : Fin M → Fin (nEv q H) → Fin Rb × Fin Rb)
    (corr : Bits (Fin (Rb * w + Rb * w)) → List (Gate ι)) (Sc : Finset ι)
    (hc : ∀ s, Circ.Frame (corr s) (· ∈ Sc)) :
    CircOn (· ∈ Finset.univ.image L.place ∪ Sc) (pSupG rt L hw encG enc m' corr) ∧
      (Finset.univ.image L.place ∪ Sc).card ≤
        Fintype.card (UReg Lx M q H w Rb (BatchW.ancN rt.k Rb) g k) + Sc.card := by
  obtain ⟨h1, h2, -⟩ := wires_pSupG rt L hw encG enc m' corr hc
  refine ⟨h1.mono fun v hv => Finset.mem_union.2 hv, ?_⟩
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right h2 _)

end Wires

/-! ### One elementary circuit -/

section Endpoint

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Lx M q H w Rb g k : ℕ}

/-- **The compact packed supply as one elementary circuit** (Sections 6.3, 6.4 and 7.3). For a
bank and a routing graph that passes its tests, and a correction without `T` gates, of at most `B`
gates of which at most `T` are Toffoli gates, acting on the wires `Uc`: the records of
`records_pSupG` (the product of the `3H` compact pending states, with `teleWeights (R w)`),
elementary gates, the worst-record Toffoli count and operation count, and the wires (at most
`card (UReg …)` of the supply's own, `card_UReg`, besides those of the correction), all of the
same circuit. -/
theorem pSupG_endpoint (rt : Router Rb (nEv q H))
    (L : ULay ι Lx M q H w Rb (BatchW.ancN rt.k Rb) g k) (hw : 0 < w)
    (encG : Bits (Fin g) ≃ Fin M) (enc : Bits (Fin k) ≃ Fin q × Fin q)
    (G : Bits (Fin Lx) → Fin M → Fin q × Fin q → Fin H → Matrix (Fin w) (Fin w) (ZMod 2))
    (m' : Fin M → Fin (nEv q H) → Fin Rb × Fin Rb) (hm : IsBank m') (hrt : BatchW.Tests m' rt)
    {corr : Bits (Fin (Rb * w + Rb * w)) → List (Gate ι)} {P : Bits ι → Prop}
    (hc : CorrValid corr L.W.labX (BatchW.bankReg L.bk) (packedQ hw G m') P)
    (hPf : Indep (fun v => ∃ s, L.f s = v) P) (hPg : Indep (fun v => ∃ a, L.W.indG a = v) P)
    (hPown : Indep L.W.Own P)
    {A : ℕ} (gsl : Fin H → Bits (Fin A) → Matrix (Fin w) (Fin w) (ZMod 2)) (b : Fin H → Fin A → ι)
    (hbY : ∀ c i c' d β, b c i ≠ L.W.yW c' d β) (hbG : ∀ c i a, b c i ≠ L.W.indG a)
    (hbP : ∀ c i p, b c i ≠ L.W.pI p)
    {l : List (Fin H × Fin 3)} (hl : l.Perm (Wires.allSlots H))
    {Kc : Type*} [Fintype Kc] [DecidableEq Kc] {E : Matrix (Bits ι) Kc ℂ}
    (hE : ∀ z k', E z k' ≠ 0 →
      L.W.Clean z ∧ (∀ p, z (L.W.pI p) = false) ∧ (∀ a, z (L.W.indG a) = false) ∧
        z ∘ L.r = bzero ∧ P z ∧ ∀ s, z (L.f s) = false)
    (hG : ∀ z k', E z k' ≠ 0 → ∀ c,
      G (z ∘ L.W.labX) (encG (z ∘ L.gB)) (enc (z ∘ L.eB)) c = gsl c (z ∘ b c))
    {B T : ℕ} (hB : ∀ s, (corr s).length ≤ B) (hT : ∀ s, ((corr s).map Gate.tof).sum ≤ T)
    (hN : ∀ s, ∀ x ∈ corr s, x.NoT) {Uc : ι → Prop} (hcU : ∀ s, Circ.Frame (corr s) Uc) :
    RecordsAre (Circ.legal (pSupG rt L hw encG enc m' corr))
      (selQ L.W.labX L.r (packedQ hw G m') * Circ.listOp (Circ.hReg L.r) * E)
      ((l.map fun cd => L.W.pendC (gsl cd.1) (b cd.1) cd).prod * E)
      1 (teleWeights (Rb * w)) ∧
    (Circ.legal (pSupG rt L hw encG enc m' corr)).Elem ∧
    (Circ.legal (pSupG rt L hw encG enc m' corr)).tofCount ≤
      2 * ((2 ^ g - 1) + (2 ^ k - 1)) +
        (2 * (H * (w + w) * (3 * (q * q) + 2 * q)) +
          (2 * (2 * (w * (2 * (rt.k * 2 ^ rt.k) + 3 * Rb))) + T)) ∧
    (Circ.legal (pSupG rt L hw encG enc m' corr)).opCount ≤
      3 * (2 * ((2 ^ (g + 1) - 1) + (2 ^ (k + 1) - 1)) +
        (H * 3 * (w + w) + 2 * (6 * (q * q) + H * (w + w) * (3 * (q * q) + 2 * q)) +
          (2 * (2 * (nEv q H * w) + 2 * (w * (2 * nEv q H + 6 * (rt.k * 2 ^ rt.k) + 3 * Rb))) +
            2 * (BatchW.ancN rt.k Rb * M) + (3 * (Rb * w + Rb * w) + B)))) ∧
    CircOn (fun v => v ∈ Finset.univ.image L.place ∨ Uc v)
      (Circ.legal (pSupG rt L hw encG enc m' corr)) ∧
    (Finset.univ.image L.place).card ≤
      Fintype.card (UReg Lx M q H w Rb (BatchW.ancN rt.k Rb) g k) := by
  obtain ⟨he, ht, ho⟩ := counts_legal_pSupG rt L hw encG enc m' corr hB hT hN
  obtain ⟨hw1, hw2, -⟩ := wires_pSupG rt L hw encG enc m' corr hcU
  exact ⟨RecordsAre.legal_iff.2 (records_pSupG rt L hw encG enc G m' hm hrt hc hPf hPg hPown gsl b
    hbY hbG hbP hl hE hG), he, ht, ho, hw1.legal, hw2⟩

end Endpoint

end USup

end Level

end Graded
