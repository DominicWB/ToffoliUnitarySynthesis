import GradedSynthesis.Colour.FedChain

/-!
# The coherent reversal of the colour bundles

The packed parent prepares the pending states of the colours in forward order: bundle `i` (the
triples `2i` and `2i + 1`) holds the six pending states of colour `i`. In the adjoint mode the
colours run in reverse order. `revB cw` exchanges, controlled by the wire `cw`, every bit of
bundle `i` with the same bit of bundle `i.rev` (controlled swaps, one Toffoli each), keeping the
three positions and the load and erase roles within each bundle. It acts on the basis as `σB`:
the slot permutation `τB` when `cw` is set, the identity otherwise (`listOp_revB`).
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 16384

namespace Graded

namespace Colour

open Prog SelLeaf Supply Bank Parity

/-! ### The slot wires of the bundles and their reversal -/

section Perm

variable {Lx g k M q bexp m K h j Rb nA s : ℕ}

/-- The index of a bit of a bundle: colour `i`, load (`false`) or erase register, call `d`,
bit `β`. -/
abbrev SIx (s w : ℕ) : Type := Fin s × Bool × Fin 3 × Fin (w + w)

/-- The joint layout with the `2 s` triples of `s` colours. -/
abbrev PFS (Lx g k M q bexp m K h j Rb nA s : ℕ) : Type :=
  PFWA Lx g k M q bexp m K h j Rb nA (2 * s)

variable (Lx g k M q bexp m K h j Rb nA s) in
/-- **The slot wires of the bundles.** -/
def ySB (x : SIx s (LeafCall.wd (hiA h j bexp) (loA h j bexp) K)) :
    PFS Lx g k M q bexp m K h j Rb nA s :=
  Sum.inl ((pWA Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA (2 * s)).yW
    (trB s x.1 x.2.1) x.2.2.1 x.2.2.2)

lemma ySB_injective : Function.Injective (ySB Lx g k M q bexp m K h j Rb nA s) := by
  rintro ⟨i, b, d, β⟩ ⟨i', b', d', β'⟩ hx
  have hx' := (pWA Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA (2 * s)).inj
    (Sum.inl_injective hx)
  simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at hx'
  obtain ⟨hc, rfl, rfl⟩ := hx'
  obtain ⟨rfl, rfl⟩ := trB_inj i b i' b' hc
  rfl

/-- The reversal of the colour of a bundle bit. -/
def revX (x : SIx s (LeafCall.wd (hiA h j bexp) (loA h j bexp) K)) :
    SIx s (LeafCall.wd (hiA h j bexp) (loA h j bexp) K) := (x.1.rev, x.2)

lemma revX_revX (x : SIx s (LeafCall.wd (hiA h j bexp) (loA h j bexp) K)) :
    revX (revX x) = x := by
  simp [revX]

variable (Lx g k M q bexp m K h j Rb nA s) in
/-- **The slot permutation**: bundle `i` to bundle `i.rev`, bit by bit. -/
noncomputable def τB : PFS Lx g k M q bexp m K h j Rb nA s → PFS Lx g k M q bexp m K h j Rb nA s :=
  Function.extend (ySB Lx g k M q bexp m K h j Rb nA s)
    (ySB Lx g k M q bexp m K h j Rb nA s ∘ revX) id

lemma τB_ySB (x : SIx s (LeafCall.wd (hiA h j bexp) (loA h j bexp) K)) :
    τB Lx g k M q bexp m K h j Rb nA s (ySB Lx g k M q bexp m K h j Rb nA s x) =
      ySB Lx g k M q bexp m K h j Rb nA s (revX x) :=
  ySB_injective.extend_apply _ _ x

lemma τB_off (v : PFS Lx g k M q bexp m K h j Rb nA s)
    (hv : ∀ x, ySB Lx g k M q bexp m K h j Rb nA s x ≠ v) :
    τB Lx g k M q bexp m K h j Rb nA s v = v :=
  Function.extend_apply' _ _ _ fun ⟨x, hx⟩ => hv x hx

lemma τB_invol (v : PFS Lx g k M q bexp m K h j Rb nA s) :
    τB Lx g k M q bexp m K h j Rb nA s (τB Lx g k M q bexp m K h j Rb nA s v) = v := by
  by_cases hv : ∃ x, ySB Lx g k M q bexp m K h j Rb nA s x = v
  · obtain ⟨x, rfl⟩ := hv
    rw [τB_ySB, τB_ySB, revX_revX]
  · simp only [not_exists] at hv
    rw [τB_off v hv, τB_off v hv]

/-- The bits of the first half of the bundles. -/
abbrev LowB (s w : ℕ) : Type := {x : SIx s w // x.1.val < x.1.rev.val}

variable (Lx g k M q bexp m K h j Rb nA s) in
/-- The pairs of exchanged wires. -/
noncomputable def pairsB : List (PFS Lx g k M q bexp m K h j Rb nA s ×
    PFS Lx g k M q bexp m K h j Rb nA s) :=
  (Finset.univ.toList : List (LowB s (LeafCall.wd (hiA h j bexp) (loA h j bexp) K))).map fun x =>
    (ySB Lx g k M q bexp m K h j Rb nA s x.1, ySB Lx g k M q bexp m K h j Rb nA s (revX x.1))

lemma low_ne_rev (x y : LowB s (LeafCall.wd (hiA h j bexp) (loA h j bexp) K)) :
    ySB Lx g k M q bexp m K h j Rb nA s x.1 ≠ ySB Lx g k M q bexp m K h j Rb nA s (revX y.1) := by
  intro hxy
  have e := ySB_injective hxy
  have h1 := x.2
  have h2 := y.2
  rw [e] at h1
  simp only [revX, Fin.rev_rev, Fin.val_rev] at h1 h2
  omega

/-- **The swaps realise `τB`.** -/
lemma listFn_swap_pairsB (z : Bits (PFS Lx g k M q bexp m K h j Rb nA s)) :
    Circ.listFn (Node.swapL (pairsB Lx g k M q bexp m K h j Rb nA s)) z =
      z ∘ τB Lx g k M q bexp m K h j Rb nA s := by
  have hr : Function.Injective fun x : LowB s (LeafCall.wd (hiA h j bexp) (loA h j bexp) K) =>
      ySB Lx g k M q bexp m K h j Rb nA s x.1 :=
    fun x y hxy => Subtype.ext (ySB_injective hxy)
  have hc : Function.Injective fun x : LowB s (LeafCall.wd (hiA h j bexp) (loA h j bexp) K) =>
      ySB Lx g k M q bexp m K h j Rb nA s (revX x.1) := fun x y hxy => by
    have e := ySB_injective hxy
    exact Subtype.ext (by rw [← revX_revX x.1, e, revX_revX])
  obtain ⟨h1, h2, h3⟩ := Node.listFn_swapL hr hc (fun x y => low_ne_rev x y)
    (Finset.univ.toList : List (LowB s (LeafCall.wd (hiA h j bexp) (loA h j bexp) K)))
    (Finset.nodup_toList _) z
  funext v
  simp only [Function.comp_apply]
  by_cases hv : ∃ x, ySB Lx g k M q bexp m K h j Rb nA s x = v
  · obtain ⟨x, rfl⟩ := hv
    rw [τB_ySB]
    rcases lt_trichotomy x.1.val x.1.rev.val with hl | he | hg
    · exact h1 ⟨x, hl⟩ (Finset.mem_toList.2 (Finset.mem_univ _))
    · have hx : revX x = x := by
        obtain ⟨i, rest⟩ := x
        simp only [revX, Prod.mk.injEq, and_true]
        exact Fin.ext he.symm
      rw [hx]
      apply h3
      intro y _
      constructor
      · intro hy
        have e := ySB_injective hy
        have h' := y.2
        rw [e] at h'
        omega
      · intro hy
        have e := ySB_injective hy
        have h' := y.2
        rw [← revX_revX y.1, e] at h'
        simp only [revX, Fin.rev_rev, Fin.val_rev] at h' he
        omega
    · have hlow : (revX x).1.val < (revX x).1.rev.val := by
        simp only [revX, Fin.rev_rev, Fin.val_rev] at hg ⊢
        omega
      have := h2 ⟨revX x, hlow⟩ (Finset.mem_toList.2 (Finset.mem_univ _))
      simp only [revX_revX] at this
      exact this
  · simp only [not_exists] at hv
    rw [τB_off v hv]
    apply h3
    intro y _
    exact ⟨hv _, hv _⟩

variable (Lx g k M q bexp m K h j Rb nA s) in
/-- **The coherent reversal of the bundles**, controlled by the wire `cw`. -/
noncomputable def revB (cw : PFS Lx g k M q bexp m K h j Rb nA s) :
    List (Gate (PFS Lx g k M q bexp m K h j Rb nA s)) :=
  Node.cswapL cw (pairsB Lx g k M q bexp m K h j Rb nA s)

variable (Lx g k M q bexp m K h j Rb nA s) in
/-- The basis map of the reversal. -/
noncomputable def σB (cw : PFS Lx g k M q bexp m K h j Rb nA s)
    (z : Bits (PFS Lx g k M q bexp m K h j Rb nA s)) : Bits (PFS Lx g k M q bexp m K h j Rb nA s) :=
  if z cw then z ∘ τB Lx g k M q bexp m K h j Rb nA s else z

lemma classical_revB (cw : PFS Lx g k M q bexp m K h j Rb nA s) :
    ∀ g' ∈ revB Lx g k M q bexp m K h j Rb nA s cw, Circ.Classical g' :=
  Node.classical_cswapL _ _

lemma listFn_revB (cw : PFS Lx g k M q bexp m K h j Rb nA s)
    (hcw : ∀ x, ySB Lx g k M q bexp m K h j Rb nA s x ≠ cw)
    (z : Bits (PFS Lx g k M q bexp m K h j Rb nA s)) :
    Circ.listFn (revB Lx g k M q bexp m K h j Rb nA s cw) z =
      σB Lx g k M q bexp m K h j Rb nA s cw z := by
  unfold revB σB
  rw [Node.listFn_cswapL]
  · split_ifs
    · exact listFn_swap_pairsB z
    · rfl
  · intro p hp
    simp only [pairsB, List.mem_map] at hp
    obtain ⟨x, -, rfl⟩ := hp
    exact ⟨low_ne_rev x x, fun h' => hcw _ h'.symm, fun h' => hcw _ h'.symm⟩

lemma listOp_revB (cw : PFS Lx g k M q bexp m K h j Rb nA s)
    (hcw : ∀ x, ySB Lx g k M q bexp m K h j Rb nA s x ≠ cw) :
    Circ.listOp (revB Lx g k M q bexp m K h j Rb nA s cw) =
      mono (σB Lx g k M q bexp m K h j Rb nA s cw) (fun _ => 1) := by
  rw [Circ.listOp_classical _ (classical_revB cw)]
  congr 1
  funext z
  exact listFn_revB cw hcw z

lemma τB_ne_cw (cw : PFS Lx g k M q bexp m K h j Rb nA s)
    (hcw : ∀ x, ySB Lx g k M q bexp m K h j Rb nA s x ≠ cw) :
    τB Lx g k M q bexp m K h j Rb nA s cw = cw := τB_off cw hcw

lemma σB_invol (cw : PFS Lx g k M q bexp m K h j Rb nA s)
    (hcw : ∀ x, ySB Lx g k M q bexp m K h j Rb nA s x ≠ cw)
    (z : Bits (PFS Lx g k M q bexp m K h j Rb nA s)) :
    σB Lx g k M q bexp m K h j Rb nA s cw (σB Lx g k M q bexp m K h j Rb nA s cw z) = z := by
  unfold σB
  by_cases hz : z cw
  · rw [if_pos hz, if_pos (by rw [Function.comp_apply, τB_ne_cw cw hcw]; exact hz)]
    funext v
    simp [τB_invol]
  · rw [if_neg hz, if_neg hz]

lemma σB_cw (cw : PFS Lx g k M q bexp m K h j Rb nA s)
    (hcw : ∀ x, ySB Lx g k M q bexp m K h j Rb nA s x ≠ cw)
    (z : Bits (PFS Lx g k M q bexp m K h j Rb nA s)) :
    σB Lx g k M q bexp m K h j Rb nA s cw z cw = z cw := by
  unfold σB
  split_ifs
  · rw [Function.comp_apply, τB_ne_cw cw hcw]
  · rfl

lemma σB_off (cw : PFS Lx g k M q bexp m K h j Rb nA s)
    (z : Bits (PFS Lx g k M q bexp m K h j Rb nA s)) (v : PFS Lx g k M q bexp m K h j Rb nA s)
    (hv : ∀ x, ySB Lx g k M q bexp m K h j Rb nA s x ≠ v) :
    σB Lx g k M q bexp m K h j Rb nA s cw z v = z v := by
  unfold σB
  split_ifs
  · rw [Function.comp_apply, τB_off v hv]
  · rfl

/-- **The reversal fixes rows with clean slots.** -/
lemma revB_mul_clean (cw : PFS Lx g k M q bexp m K h j Rb nA s)
    (hcw : ∀ x, ySB Lx g k M q bexp m K h j Rb nA s x ≠ cw) {Kc : Type*}
    (E : Matrix (Bits (PFS Lx g k M q bexp m K h j Rb nA s)) Kc ℂ)
    (hE : ∀ z k', E z k' ≠ 0 → ∀ x, z (ySB Lx g k M q bexp m K h j Rb nA s x) = false) :
    Circ.listOp (revB Lx g k M q bexp m K h j Rb nA s cw) * E = E := by
  rw [listOp_revB cw hcw]
  ext z k'
  rw [mono_mul_apply]
  have hfix : ∀ y, (∀ x, y (ySB Lx g k M q bexp m K h j Rb nA s x) = false) →
      σB Lx g k M q bexp m K h j Rb nA s cw y = y := by
    intro y hy
    funext v
    by_cases hv : ∃ x, ySB Lx g k M q bexp m K h j Rb nA s x = v
    · obtain ⟨x, rfl⟩ := hv
      unfold σB
      split_ifs
      · rw [Function.comp_apply, τB_ySB, hy, hy]
      · rfl
    · simp only [not_exists] at hv
      exact σB_off cw y v hv
  rw [Finset.sum_eq_single (σB Lx g k M q bexp m K h j Rb nA s cw z)]
  · rw [σB_invol cw hcw, if_pos rfl, one_mul]
    by_cases h0 : E (σB Lx g k M q bexp m K h j Rb nA s cw z) k' = 0
    · rw [h0]
      by_contra hz
      have hc := hE z k' (Ne.symm hz)
      rw [hfix z hc] at h0
      exact hz h0.symm
    · have hc := hE _ k' h0
      have := hfix _ hc
      rw [σB_invol cw hcw] at this
      rw [← this]
  · intro b _ hb
    rw [if_neg]
    intro hzb
    apply hb
    rw [hzb, σB_invol cw hcw]
  · simp

end Perm

/-! ### Diagonal phases and Hadamard layers under the reversal -/

section Gen

variable {ι : Type} [Fintype ι] [DecidableEq ι] {α : Type*}

lemma liftOp_list_prod {κ : Type} [Fintype κ] [DecidableEq κ] {f : κ → ι}
    (hf : Function.Injective f) : ∀ l : List (Op κ), liftOp f l.prod = (l.map (liftOp f)).prod
  | [] => by simp [liftOp_one hf]
  | X :: l => by rw [List.prod_cons, liftOp_mul hf, liftOp_list_prod hf l, List.map_cons, List.prod_cons]

/-- **Regrouping diagonal-then-Hadamard blocks** on pairwise distinct registers: the phases first,
then one Hadamard layer. -/
lemma prod_mono_hReg {n : ℕ} (L : List α) (hL : L.Nodup) (θ : α → Bits ι → ℂ) (r : α → Fin n → ι)
    (hind : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → Indep (fun v => ∃ i, r a i = v) (θ b)) :
    (L.map fun a => mono id (θ a) * Circ.listOp (Circ.hReg (r a))).prod =
      mono id (fun z => (L.map fun a => θ a z).prod) *
        Circ.listOp (L.reverse.flatMap fun a => Circ.hReg (r a)) := by
  induction L with
  | nil => simp [mono_id_one, Circ.listOp]
  | cons a L ih =>
    have ha : a ∉ L := (List.nodup_cons.1 hL).1
    have ih' := ih (List.nodup_cons.1 hL).2 fun a' ha' b hb hab =>
      hind a' (List.mem_cons_of_mem _ ha') b (List.mem_cons_of_mem _ hb) hab
    rw [List.map_cons, List.prod_cons, ih', List.reverse_cons, List.flatMap_append,
      Circ.listOp_append, List.flatMap_singleton]
    have hc : Circ.listOp (Circ.hReg (r a)) * mono id (fun z => (L.map fun b => θ b z).prod) =
        mono id (fun z => (L.map fun b => θ b z).prod) * Circ.listOp (Circ.hReg (r a)) := by
      refine (comm_mono_id_of_pres (pres_of_frame (frame_hReg (r a))) ?_).symm.eq
      intro z z' hzz
      exact congrArg List.prod (List.map_congr_left fun b hb =>
        hind a List.mem_cons_self b (List.mem_cons_of_mem _ hb) (fun e => ha (e ▸ hb)) z z' hzz)
    have e : mono id (fun z => ((a :: L).map fun b => θ b z).prod) =
        mono id (θ a) * mono id (fun z => (L.map fun b => θ b z).prod) := by
      rw [mono_mul_mono]
      congr 1
    rw [e, Matrix.mul_assoc, ← Matrix.mul_assoc (Circ.listOp (Circ.hReg (r a))), hc]
    simp only [Matrix.mul_assoc]

/-- **A diagonal phase through a basis permutation.** -/
lemma mono_comm_mono_id {σ : Bits ι → Bits ι} (θ θ' : Bits ι → ℂ) (h : ∀ z, θ z = θ' (σ z)) :
    mono σ (fun _ => 1) * mono id θ = mono id θ' * mono σ (fun _ => 1) := by
  rw [mono_mul_mono, mono_mul_mono]
  congr 1
  funext z
  simp [h z]

/-- **A Hadamard layer through a controlled permutation of its wires.** -/
lemma comm_cperm_hLayer {τ : ι → ι} (hτ : ∀ v, τ (τ v) = v) (cw : ι) (hcw : τ cw = cw)
    (WS : List ι) (hnd : WS.Nodup) (hcwWS : cw ∉ WS) (hoff : ∀ v, v ∉ WS → τ v = v)
    (hperm : (WS.map τ).Perm WS) :
    Commute (mono (fun z : Bits ι => if z cw then z ∘ τ else z) (fun _ => 1))
      (Circ.listOp (Circ.hLayer WS)) := by
  set σ : Bits ι → Bits ι := fun z => if z cw then z ∘ τ else z with hσ
  have hσσ : ∀ z, σ (σ z) = z := by
    intro z
    simp only [hσ]
    by_cases hz : z cw
    · rw [if_pos hz, if_pos (by rw [Function.comp_apply, hcw]; exact hz)]
      funext v; simp [hτ]
    · rw [if_neg hz, if_neg hz]
  have hσcw : ∀ z, σ z cw = z cw := by
    intro z; simp only [hσ]; split_ifs <;> simp [hcw]
  show mono σ (fun _ => 1) * Circ.listOp (Circ.hLayer WS) =
    Circ.listOp (Circ.hLayer WS) * mono σ (fun _ => 1)
  ext z z'
  have e1 : (mono σ (fun _ => 1) * Circ.listOp (Circ.hLayer WS)) z z' =
      Circ.listOp (Circ.hLayer WS) (σ z) z' := by
    rw [mono_mul_apply, Finset.sum_eq_single (σ z)]
    · rw [hσσ, if_pos rfl, one_mul]
    · intro b _ hb
      rw [if_neg]
      intro hzb; apply hb; rw [hzb, hσσ]
    · simp
  have e2 : (Circ.listOp (Circ.hLayer WS) * mono σ (fun _ => 1)) z z' =
      Circ.listOp (Circ.hLayer WS) z (σ z') := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (σ z')]
    · rw [mono_apply, if_pos rfl, mul_one]
    · intro b _ hb
      rw [mono_apply, if_neg, mul_zero]
      intro hbz; apply hb; rw [hbz]
    · simp
  rw [e1, e2, Circ.listOp_hLayer WS hnd, Circ.listOp_hLayer WS hnd]
  by_cases hz : z cw <;> by_cases hz' : z' cw
  · -- both set
    have hs : σ z = z ∘ τ := by simp only [hσ, if_pos hz]
    have hs' : σ z' = z' ∘ τ := by simp only [hσ, if_pos hz']
    rw [hs, hs']
    have hag : (∀ v, v ∉ WS → (z ∘ τ) v = z' v) ↔ ∀ v, v ∉ WS → z v = (z' ∘ τ) v := by
      constructor
      · intro hh v hv
        have := hh v hv
        simp only [Function.comp_apply, hoff v hv] at this ⊢
        exact this
      · intro hh v hv
        have := hh v hv
        simp only [Function.comp_apply, hoff v hv] at this ⊢
        exact this
    by_cases hA : ∀ v, v ∉ WS → (z ∘ τ) v = z' v
    · rw [if_pos hA, if_pos (hag.1 hA)]
      rw [← (hperm.map fun w => hadamardMat (z w) ((z' ∘ τ) w)).prod_eq, List.map_map]
      congr 1
      refine List.map_congr_left fun w _ => ?_
      simp [hτ]
    · rw [if_neg hA, if_neg (fun h' => hA (hag.2 h'))]
  · -- `z` set, `z'` clear: both vanish
    rw [if_neg, if_neg]
    · intro hh; have := hh cw hcwWS; simp only [hσcw] at this; rw [this] at hz; exact hz' hz
    · intro hh; have := hh cw hcwWS; rw [hσcw] at this; rw [← this] at hz'; exact hz' hz
  · rw [if_neg, if_neg]
    · intro hh; have := hh cw hcwWS; simp only [hσcw] at this; rw [← this] at hz'; exact hz hz'
    · intro hh; have := hh cw hcwWS; rw [hσcw] at this; rw [this] at hz; exact hz hz'
  · have hs : σ z = z := by simp only [hσ, if_neg hz]
    have hs' : σ z' = z' := by simp only [hσ, if_neg hz']
    rw [hs, hs']

end Gen

/-! ### Colours and bits of the triples -/

section Triples

variable {s : ℕ}

/-- The colour of a triple. -/
def colOf (c : Fin (2 * s)) : Fin s := ⟨c / 2, by omega⟩

/-- The load (`false`) or erase (`true`) role of a triple. -/
def bitOf (c : Fin (2 * s)) : Bool := decide (c.val % 2 = 1)

lemma trB_colOf (c : Fin (2 * s)) : trB s (colOf c) (bitOf c) = c := by
  apply Fin.ext
  simp only [trB, colOf, bitOf]
  by_cases hc : c.val % 2 = 1 <;> simp [hc] <;> omega

lemma colOf_trB (i : Fin s) (b : Bool) : colOf (trB s i b) = i := by
  apply Fin.ext
  simp only [colOf, trB]
  have := Bool.toNat_le b
  omega

lemma bitOf_trB (i : Fin s) (b : Bool) : bitOf (trB s i b) = b := by
  simp only [bitOf, trB]
  cases b <;> simp

/-- The triple of the reversed colour with the same role. -/
def revT (c : Fin (2 * s)) : Fin (2 * s) := trB s (colOf c).rev (bitOf c)

lemma revT_trB (i : Fin s) (b : Bool) : revT (trB s i b) = trB s i.rev b := by
  simp only [revT, colOf_trB, bitOf_trB]

lemma colOf_revT (c : Fin (2 * s)) : colOf (revT c) = (colOf c).rev := by
  rw [revT, colOf_trB]

lemma bitOf_revT (c : Fin (2 * s)) : bitOf (revT c) = bitOf c := by
  rw [revT, bitOf_trB]

lemma revT_revT (c : Fin (2 * s)) : revT (revT c) = c := by
  rw [revT, colOf_revT, bitOf_revT, Fin.rev_rev, trB_colOf]

/-- The reversal of the slots. -/
def rvS (cd : Fin (2 * s) × Fin 3) : Fin (2 * s) × Fin 3 := (revT cd.1, cd.2)

lemma mem_lB (cd : Fin (2 * s) × Fin 3) : cd ∈ lB s :=
  (lB_perm s).mem_iff.2 (Wires.mem_allSlots cd)

lemma lB_map_rvS_perm : ((lB s).map rvS).Perm (lB s) := by
  have hinj : Function.Injective (rvS (s := s)) := fun a b hab => by
    have := congrArg rvS hab
    simpa [rvS, revT_revT] using this
  rw [List.perm_ext_iff_of_nodup ((lB_nodup s).map hinj) (lB_nodup s)]
  intro cd
  simp only [List.mem_map, iff_true_intro (mem_lB cd), iff_true]
  exact ⟨rvS cd, mem_lB _, by simp [rvS, revT_revT]⟩

end Triples

/-! ### The six pending states of all colours under the reversal -/

section Six

open Round Depth

variable {l Lx g k M q h j Rb nA s : ℕ}

lemma τB_yW (c : Fin (2 * s)) (d : Fin 3)
    (β : Fin (LeafCall.wd (hiA h j (bexp l)) (loA h j (bexp l)) (KL l) +
      LeafCall.wd (hiA h j (bexp l)) (loA h j (bexp l)) (KL l))) :
    τB Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA s
        (Sum.inl ((pWA Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l)) (loA h j (bexp l))
          Rb nA (2 * s)).yW c d β)) =
      Sum.inl ((pWA Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l)) (loA h j (bexp l))
        Rb nA (2 * s)).yW (revT c) d β) := by
  have := τB_ySB (Lx := Lx) (g := g) (k := k) (M := M) (q := q) (bexp := bexp l) (m := gridExp l)
    (K := KL l) (h := h) (j := j) (Rb := Rb) (nA := nA) (s := s) (colOf c, bitOf c, d, β)
  simp only [ySB, revX, trB_colOf] at this
  rw [this]
  rfl

variable (M q Rb nA) in
/-- The phase of the pending state of the table `tab'` on the slot `cd`. -/
noncomputable def θS (tab' : Bits (Fin (Lx + g + k)) → Bits (Fin (hiA h j (bexp l))) →
      Bits (Fin (loA h j (bexp l))) → Bits (Fin (KL l))) (cd : Fin (2 * s) × Fin 3)
    (z : Bits (PFS Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA s)) : ℂ :=
  sgn (zquad (blockQ (XorLk.Wires.lkF tab' (z ∘ (Sum.inl ∘ cLA Lx g k M q (bexp l) (gridExp l) (KL l)
    (hiA h j (bexp l)) (loA h j (bexp l)) Rb nA (2 * s)))))
    (z ∘ (Sum.inl ∘ (pWA Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l)) (loA h j (bexp l))
      Rb nA (2 * s)).yW cd.1 cd.2)))

lemma liftOp_pendC_θS (tab' : Bits (Fin (Lx + g + k)) → Bits (Fin (hiA h j (bexp l))) →
      Bits (Fin (loA h j (bexp l))) → Bits (Fin (KL l))) (cd : Fin (2 * s) × Fin 3) :
    liftOp (Sum.inl : _ → PFS Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA s)
        ((pWA Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l)) (loA h j (bexp l)) Rb nA
          (2 * s)).pendC (XorLk.Wires.lkF tab') (cLA Lx g k M q (bexp l) (gridExp l) (KL l)
            (hiA h j (bexp l)) (loA h j (bexp l)) Rb nA (2 * s)) cd) =
      mono id (θS M q Rb nA tab' cd) * Circ.listOp (Circ.hReg (Sum.inl ∘ (pWA Lx g k M q (bexp l)
        (gridExp l) (KL l) (hiA h j (bexp l)) (loA h j (bexp l)) Rb nA (2 * s)).yW cd.1 cd.2)) := by
  unfold Wires.pendC
  rw [liftOp_mul Sum.inl_injective, liftOp_selQ Sum.inl_injective, liftOp_hReg Sum.inl_injective]
  rfl

variable (M q Rb nA) in
/-- The phase of all pending states, colour `i` with the table `tab i`. -/
noncomputable def ΘS (tab : Fin s → Bits (Fin (Lx + g + k)) → Bits (Fin (hiA h j (bexp l))) →
      Bits (Fin (loA h j (bexp l))) → Bits (Fin (KL l)))
    (z : Bits (PFS Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA s)) : ℂ :=
  ((lB s).map fun cd => θS M q Rb nA (tabB tab cd.1) cd z).prod

variable (l Lx g k M q h j Rb nA s) in
/-- The Hadamard wires of all slots. -/
noncomputable def wsAll : List (PFS Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA s) :=
  (lB s).reverse.flatMap fun cd => List.ofFn (Sum.inl ∘ (pWA Lx g k M q (bexp l) (gridExp l) (KL l)
    (hiA h j (bexp l)) (loA h j (bexp l)) Rb nA (2 * s)).yW cd.1 cd.2)

lemma mem_wsAll (v : PFS Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA s) :
    v ∈ wsAll l Lx g k M q h j Rb nA s ↔ ∃ x, ySB Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA s x = v := by
  simp only [wsAll, List.mem_flatMap, List.mem_reverse, List.mem_ofFn, Function.comp_apply]
  constructor
  · rintro ⟨cd, -, β, rfl⟩
    refine ⟨(colOf cd.1, bitOf cd.1, cd.2, β), ?_⟩
    simp only [ySB, trB_colOf]
  · rintro ⟨⟨i, b, d, β⟩, rfl⟩
    exact ⟨(trB s i b, d), mem_lB _, β, rfl⟩

lemma wsAll_nodup : (wsAll l Lx g k M q h j Rb nA s).Nodup := by
  unfold wsAll
  refine List.nodup_flatMap.2 ⟨fun cd _ => List.nodup_ofFn.2 fun β β' hβ => ?_, ?_⟩
  · have := (pWA Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l)) (loA h j (bexp l)) Rb nA
      (2 * s)).inj (Sum.inl_injective hβ)
    simpa using this
  · refine (List.nodup_reverse.2 (lB_nodup s)).pairwise_of_forall_ne fun cd _ cd' _ hne => ?_
    intro v h1 h2
    simp only [List.mem_ofFn, Function.comp_apply] at h1 h2
    obtain ⟨β, rfl⟩ := h1
    obtain ⟨β', hβ'⟩ := h2
    have := (pWA Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l)) (loA h j (bexp l)) Rb nA
      (2 * s)).inj (Sum.inl_injective hβ')
    simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at this
    exact hne (Prod.ext this.1.symm this.2.1.symm)

lemma listOp_wsAll :
    Circ.listOp ((lB s).reverse.flatMap fun cd => Circ.hReg (Sum.inl ∘ (pWA Lx g k M q (bexp l)
      (gridExp l) (KL l) (hiA h j (bexp l)) (loA h j (bexp l)) Rb nA (2 * s)).yW cd.1 cd.2)) =
      Circ.listOp (Circ.hLayer (wsAll l Lx g k M q h j Rb nA s)) := by
  unfold wsAll Circ.hLayer
  rw [List.map_flatMap]
  rfl

end Six

section RevSix

open Round Depth

variable {l Lx g k M q h j Rb nA s : ℕ}

/-- **The tables of the time slots**: colour `i` reads the table of colour `i.rev` when the label
bit `kD` (the copied direction) is set. -/
def tabR {T : Type*} (tab : Fin s → Bits (Fin (Lx + g + k)) → T) (kD : Fin (Lx + g + k))
    (i : Fin s) : Bits (Fin (Lx + g + k)) → T :=
  fun lb => if lb kD then tab i.rev lb else tab i lb

lemma θS_congr {tab' tab'' : Bits (Fin (Lx + g + k)) → Bits (Fin (hiA h j (bexp l))) →
      Bits (Fin (loA h j (bexp l))) → Bits (Fin (KL l))} (cd : Fin (2 * s) × Fin 3)
    (z : Bits (PFS Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA s))
    (htab : tab' (z ∘ (Sum.inl ∘ cLA Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l))
      (loA h j (bexp l)) Rb nA (2 * s))) = tab'' (z ∘ (Sum.inl ∘ cLA Lx g k M q (bexp l) (gridExp l)
        (KL l) (hiA h j (bexp l)) (loA h j (bexp l)) Rb nA (2 * s)))) :
    θS M q Rb nA tab' cd z = θS M q Rb nA tab'' cd z := by
  unfold θS XorLk.Wires.lkF XorLk.Wires.tabZ
  rw [htab]

/-- **All six pending states of all colours** as one phase and one Hadamard layer. -/
lemma prod_sixL_eq (tab : Fin s → Bits (Fin (Lx + g + k)) → Bits (Fin (hiA h j (bexp l))) →
      Bits (Fin (loA h j (bexp l))) → Bits (Fin (KL l))) :
    ((List.finRange s).map (sixL M q Rb nA (trB s) tab)).prod =
      mono id (ΘS M q Rb nA tab) * Circ.listOp (Circ.hLayer (wsAll l Lx g k M q h j Rb nA s)) := by
  rw [← liftOp_slots_prod (tabB tab) tab (trB s) (fun i b => tabB_trB tab i b) (List.finRange s),
    liftOp_list_prod Sum.inl_injective, List.map_map]
  change ((lB s).map _).prod = _
  have e : ∀ cd ∈ lB s, ((liftOp (Sum.inl : _ → PFS Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA
      s)) ∘ fun cd => (pWA Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l))
        (loA h j (bexp l)) Rb nA (2 * s)).pendC (XorLk.Wires.lkF (tabB tab cd.1))
          (cLA Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l)) (loA h j (bexp l)) Rb nA
            (2 * s)) cd) cd =
      mono id (θS M q Rb nA (tabB tab cd.1) cd) * Circ.listOp (Circ.hReg (Sum.inl ∘ (pWA Lx g k M q
        (bexp l) (gridExp l) (KL l) (hiA h j (bexp l)) (loA h j (bexp l)) Rb nA (2 * s)).yW cd.1
          cd.2)) := fun cd _ => liftOp_pendC_θS _ cd
  rw [List.map_congr_left e, prod_mono_hReg (lB s) (lB_nodup s) _ _ ?_, listOp_wsAll]
  · rfl
  · intro a _ b _ hab z z' hzz
    have hl : z ∘ (Sum.inl ∘ cLA Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l))
        (loA h j (bexp l)) Rb nA (2 * s)) = z' ∘ (Sum.inl ∘ cLA Lx g k M q (bexp l) (gridExp l)
          (KL l) (hiA h j (bexp l)) (loA h j (bexp l)) Rb nA (2 * s)) :=
      funext fun i => hzz _ fun ⟨β, hβ⟩ => by simp [cLA, Wires.yW] at hβ
    have hy : z ∘ (Sum.inl ∘ (pWA Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l))
        (loA h j (bexp l)) Rb nA (2 * s)).yW b.1 b.2) = z' ∘ (Sum.inl ∘ (pWA Lx g k M q (bexp l)
          (gridExp l) (KL l) (hiA h j (bexp l)) (loA h j (bexp l)) Rb nA (2 * s)).yW b.1 b.2) :=
      funext fun β => hzz _ fun ⟨β', hβ'⟩ => by
        have := (pWA Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l)) (loA h j (bexp l)) Rb
          nA (2 * s)).inj (Sum.inl_injective hβ')
        simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at this
        exact hab (Prod.ext this.1 this.2.1)
    unfold θS
    rw [hl, hy]

/-- **The coherent reversal turns the forward bundles into the time slots' bundles.** Controlled by
the label bit `kD`, the reversal takes the pending states of the colours in forward order (bundle
`i` with the table of colour `i`) to those of the time slots (bundle `i` with the table of colour
`i` when `kD` is clear and of colour `i.rev` when it is set). -/
theorem revB_sixL (tab : Fin s → Bits (Fin (Lx + g + k)) → Bits (Fin (hiA h j (bexp l))) →
      Bits (Fin (loA h j (bexp l))) → Bits (Fin (KL l))) (kD : Fin (Lx + g + k)) :
    Circ.listOp (revB Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA s
        (Sum.inl (cLA Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l)) (loA h j (bexp l))
          Rb nA (2 * s) kD))) * ((List.finRange s).map (sixL M q Rb nA (trB s) tab)).prod =
      ((List.finRange s).map (sixL M q Rb nA (trB s) (tabR tab kD))).prod *
        Circ.listOp (revB Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA s
          (Sum.inl (cLA Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l)) (loA h j (bexp l))
            Rb nA (2 * s) kD))) := by
  set cw : PFS Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA s :=
    Sum.inl (cLA Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l)) (loA h j (bexp l)) Rb nA
      (2 * s) kD) with hcwdef
  have hcw : ∀ x, ySB Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA s x ≠ cw := by
    intro x hx
    simp [ySB, hcwdef, cLA, Wires.yW] at hx
  have hlab : ∀ i, τB Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA s
      (Sum.inl (cLA Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l)) (loA h j (bexp l)) Rb
        nA (2 * s) i)) = Sum.inl (cLA Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l))
          (loA h j (bexp l)) Rb nA (2 * s) i) := fun i =>
    τB_off _ fun x hx => by simp [ySB, cLA, Wires.yW] at hx
  rw [prod_sixL_eq, prod_sixL_eq, listOp_revB cw hcw, ← Matrix.mul_assoc,
    mono_comm_mono_id (ΘS M q Rb nA tab) (ΘS M q Rb nA (tabR tab kD)) ?_, Matrix.mul_assoc,
    Matrix.mul_assoc]
  · congr 1
    have hc := comm_cperm_hLayer (τ := τB Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA s)
      τB_invol cw (τB_ne_cw cw hcw) (wsAll l Lx g k M q h j Rb nA s) wsAll_nodup
      (fun hm => by obtain ⟨x, hx⟩ := (mem_wsAll _).1 hm; exact hcw x hx)
      (fun v hv => τB_off v fun x hx => hv ((mem_wsAll _).2 ⟨x, hx⟩)) ?_
    · exact hc.eq
    · have hinj : Function.Injective (τB Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA s) :=
        fun a b hab => by rw [← τB_invol a, hab, τB_invol]
      rw [List.perm_ext_iff_of_nodup (wsAll_nodup.map hinj) wsAll_nodup]
      intro v
      simp only [List.mem_map]
      constructor
      · rintro ⟨w, hw, rfl⟩
        obtain ⟨x, rfl⟩ := (mem_wsAll _).1 hw
        rw [τB_ySB]
        exact (mem_wsAll _).2 ⟨_, rfl⟩
      · intro hv
        obtain ⟨x, rfl⟩ := (mem_wsAll _).1 hv
        exact ⟨ySB Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA s (revX x),
          (mem_wsAll _).2 ⟨_, rfl⟩, by rw [τB_ySB, revX_revX]⟩
  · intro z
    unfold σB
    by_cases hz : z cw
    · rw [if_pos hz]
      unfold ΘS
      have hterm : ∀ cd : Fin (2 * s) × Fin 3, θS M q Rb nA (tabB (tabR tab kD) cd.1) cd
          (z ∘ τB Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA s) =
          θS M q Rb nA (tabB tab (rvS cd).1) (rvS cd) z := by
        intro cd
        have hl : (z ∘ τB Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA s) ∘
            (Sum.inl ∘ cLA Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l))
              (loA h j (bexp l)) Rb nA (2 * s)) = z ∘ (Sum.inl ∘ cLA Lx g k M q (bexp l) (gridExp l)
                (KL l) (hiA h j (bexp l)) (loA h j (bexp l)) Rb nA (2 * s)) :=
          funext fun i => by simp only [Function.comp_apply, hlab]
        have hy : (z ∘ τB Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA s) ∘
            (Sum.inl ∘ (pWA Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l))
              (loA h j (bexp l)) Rb nA (2 * s)).yW cd.1 cd.2) = z ∘ (Sum.inl ∘ (pWA Lx g k M q
                (bexp l) (gridExp l) (KL l) (hiA h j (bexp l)) (loA h j (bexp l)) Rb nA (2 * s)).yW
                  (rvS cd).1 (rvS cd).2) :=
          funext fun β => by simp only [Function.comp_apply, τB_yW, rvS]
        have ht : tabB (tabR tab kD) cd.1 (z ∘ (Sum.inl ∘ cLA Lx g k M q (bexp l) (gridExp l) (KL l)
            (hiA h j (bexp l)) (loA h j (bexp l)) Rb nA (2 * s))) =
            tabB tab (rvS cd).1 (z ∘ (Sum.inl ∘ cLA Lx g k M q (bexp l) (gridExp l) (KL l)
              (hiA h j (bexp l)) (loA h j (bexp l)) Rb nA (2 * s))) := by
          have hk : (z ∘ (Sum.inl ∘ cLA Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l))
              (loA h j (bexp l)) Rb nA (2 * s))) kD = true := hz
          show tabR tab kD (colOf cd.1) _ = tab (colOf (revT cd.1)) _
          rw [tabR, if_pos hk, colOf_revT]
        have h1 : θS M q Rb nA (tabB (tabR tab kD) cd.1) cd
            (z ∘ τB Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA s) =
            θS M q Rb nA (tabB (tabR tab kD) cd.1) (rvS cd) z := by
          unfold θS; rw [hl, hy]
        rw [h1]
        exact θS_congr (rvS cd) z ht
      simp only [hterm]
      have e : (lB s).map (fun cd => θS M q Rb nA (tabB tab (rvS cd).1) (rvS cd) z) =
          ((lB s).map rvS).map (fun cd => θS M q Rb nA (tabB tab cd.1) cd z) := by
        rw [List.map_map]; rfl
      rw [e]
      exact (lB_map_rvS_perm.map _).prod_eq.symm
    · rw [if_neg hz]
      unfold ΘS
      refine congrArg List.prod (List.map_congr_left fun cd _ => θS_congr cd z ?_)
      have hk : (z ∘ (Sum.inl ∘ cLA Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l))
          (loA h j (bexp l)) Rb nA (2 * s))) kD = false := by simpa using hz
      show tab (colOf cd.1) _ = tabR tab kD (colOf cd.1) _
      rw [tabR, if_neg (by rw [hk]; decide)]

end RevSix

/-! ### The packed parent supplying all colours, with the coherent reversal -/

section Inv

open Round Depth

variable {l Lx g k M q h j Rb nA s : ℕ}

/-- **A label-selected colour operation changes only the node's wires.** -/
lemma pres_colTd {bexp m K L : ℕ} {C : Type} [Fintype C] [DecidableEq C]
    (Uf : Bits (Fin L) → Bits (FW h j) → Bits (FW h j) → Op (LW m ⊕ Fin bexp))
    (col : Bits (Fin L) → Fin h → Bool) :
    Supply.Pres (colTd bexp m K L h j C Uf col)
      (fun v => ∃ u, nodC bexp m K L h j C 23 (2 * h) (nW h j m) u = v) := by
  unfold colTd
  refine pres_mono' (pres_liftOp Sum.inl_injective (pres_selOpG _)) ?_
  rintro v ⟨a, ⟨u, rfl⟩, rfl⟩
  exact ⟨u, rfl⟩

/-- The forward table of colour `i`: the compact table of its colour `t i`. -/
noncomputable def tabF (t : Fin s → Fin h → Bool)
    (kids : Bits (Fin (Lx + g + k)) → Bits (FW h j) → Bits (FW h j) → Bits (Fin (KL l)))
    (i : Fin s) : Bits (Fin (Lx + g + k)) → Bits (Fin (hiA h j (bexp l))) →
      Bits (Fin (loA h j (bexp l))) → Bits (Fin (KL l)) :=
  fun lb => tableC (t i) (kids lb)

lemma tabR_tabF (t : Fin s → Fin h → Bool)
    (kids : Bits (Fin (Lx + g + k)) → Bits (FW h j) → Bits (FW h j) → Bits (Fin (KL l)))
    (kD : Fin (Lx + g + k)) (i : Fin s) :
    tabR (tabF t kids) kD i = tabS (t i) (t i.rev) kD kids := by
  funext lb
  unfold tabR tabF tabS colSel
  split_ifs <;> rfl

variable (l M q h j Rb nA) in
/-- **The time slots of an invocation after the supply**: the reversal of the bundles controlled
by the label bit `kD`, the decoder of the call label, the time slots in order (slot `i` the
label-selected colour of `t i` and `t i.rev`, on the triples `2i`, `2i + 1`) and the decoder
reversed. -/
noncomputable def revCoreC (t : Fin s → Fin h → Bool)
    (kids : Bits (Fin (Lx + g + k)) → Bits (FW h j) → Bits (FW h j) → Bits (Fin (KL l)))
    (kD : Fin (Lx + g + k)) :
    Circ (PFWA Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA (2 * s)) :=
  (Circ.ofList (revB Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA s
      (Sum.inl (cLA Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l)) (loA h j (bexp l)) Rb
        nA (2 * s) kD)))).seq
    ((Circ.ofList (fDecA Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA (2 * s))).seq
      ((chainG M q Rb nA (trB s)
        (fun i => colourS l (Lx + g + k) h j (t i) (t i.rev) kD (tabS (t i) (t i.rev) kD kids))
        (List.finRange s)).seq
        (Circ.ofList (fDecA Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA (2 * s)).reverse)))

variable (M q Rb nA) in
/-- The time slots' colour operations, slot `i` the colour `colSel (t i) (t i.rev) kD` of the
label, placed on its triples; slot `0` first. -/
noncomputable def slotOps (F : SeedFamily l) (hl : 4095 ≤ l) (t : Fin s → Fin h → Bool)
    (kids : Bits (Fin (Lx + g + k)) → Bits (FW h j) → Bits (FW h j) → Bits (Fin (KL l)))
    (kD : Fin (Lx + g + k)) : Op (PFWA Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA (2 * s)) :=
  ((List.finRange s).map fun i =>
    liftOp (pfCA Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA (2 * s) (trB s i))
      (colTd (bexp l) (gridExp l) (KL l) (Lx + g + k) h j (CcP Lx g k)
        (fun lb p r => decU (F := F) hl 0 (kids lb p r)) (colSel (t i) (t i.rev) kD))).reverse.prod

/-- The conditions of the time slots on the rows: clean correction indicators and load wire,
clean computed registers and modes and good calls for every colour. -/
def SlotCond (s : ℕ)
    (z : Bits (PFWA Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA (2 * s))) : Prop :=
  ((∀ a, z (Sum.inl (cEA Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l))
      (loA h j (bexp l)) Rb nA (2 * s) a)) = false) ∧
    z (Sum.inl (cTA Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l))
      (loA h j (bexp l)) Rb nA (2 * s))) = false) ∧
  ∀ i, CleanA (z ∘ pfCA Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA (2 * s) (trB s i)) ∧
    ∀ d, Good (z ∘ pfCA Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA (2 * s) (trB s i) ∘
      callC (n1 := 23) (n2 := 2 * h) (n3 := nW h j (gridExp l)) d)

lemma slotCond_clean (z : Bits (PFWA Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA (2 * s)))
    (hz : SlotCond (l := l) s z) (x : SIx s (LeafCall.wd (hiA h j (bexp l)) (loA h j (bexp l)) (KL l))) :
    z (ySB Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA s x) = false := by
  obtain ⟨i, b, d, β⟩ := x
  have hG := (hz.2 i).2 d
  cases b
  · have e := congrFun hG.2.2.2.1 β
    simpa [ySB, pfC_resA, bzero] using e
  · have e := congrFun hG.2.2.2.2 β
    simpa [ySB, pfC_resA, bzero] using e

/-- **The records of the time slots after the supply.** For every input whose rows satisfy
`SlotCond`, the circuit takes the forward pending states of the colours (bundle `i` with the
forward table of colour `i`) to the time slots' colour operations, with the records
`teleWeights (6 s w)`. -/
theorem records_revCore (F : SeedFamily l) (hl : 4095 ≤ l) (t : Fin s → Fin h → Bool)
    (kids : Bits (Fin (Lx + g + k)) → Bits (FW h j) → Bits (FW h j) → Bits (Fin (KL l)))
    (kD : Fin (Lx + g + k)) {Kc : Type*} [Fintype Kc] [DecidableEq Kc]
    (E : Matrix (Bits (PFWA Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA (2 * s))) Kc ℂ)
    (hE : ∀ z k', E z k' ≠ 0 → SlotCond (l := l) s z) :
    RecordsAre (revCoreC l M q h j Rb nA t kids kD)
      (((List.finRange s).map (sixL M q Rb nA (trB s) (tabF t kids))).prod * E)
      (slotOps M q Rb nA F hl t kids kD * E) 1
      (teleWeights (6 * LeafCall.wd (hiA h j (bexp l)) (loA h j (bexp l)) (KL l) * s)) := by
  have hinj : ∀ i, Function.Injective (trB s i) := fun i b b' hb => (trB_inj i b i b' hb).2
  have h2 := records_around fDec_classicalA
    (chainG M q Rb nA (trB s)
      (fun i => colourS l (Lx + g + k) h j (t i) (t i.rev) kD (tabS (t i) (t i.rev) kD kids))
      (List.finRange s))
    (Cond := fun z => ∀ i ∈ List.finRange s, AdmC (GoodInd labW eInd tInd)
      (z ∘ pfCA Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA (2 * s) (trB s i)))
    (Commute.list_prod_right _ _ fun X hX => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hX
      exact comm_fDec_sixTA _ (trB s i)).eq
    (Commute.list_prod_right _ _ fun X hX => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hX)
      unfold colTd
      exact comm_fDec_selA (hinj i) _)
    (fun z hz i _ => cond_fDecA (hinj i) z hz.1.1 hz.1.2 (hz.2 i).1 (hz.2 i).2)
    (fun E hE' => records_chainG (trB s) trB_inj _ (fun i => tabS (t i) (t i.rev) kD kids) _
      (fun i => pres_colTd _ _)
      (fun i E hE'' => colourS_records F hl (t i) (t i.rev) kD kids (pfC_injectiveA (hinj i)) E hE'')
      (List.finRange s) (List.nodup_finRange s) E hE')
    (E₀ := E) hE
  rw [List.length_finRange] at h2
  have hcw : ∀ x, ySB Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA s x ≠
      Sum.inl (cLA Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l)) (loA h j (bexp l)) Rb
        nA (2 * s) kD) := by
    intro x hx
    simp [ySB, cLA, Wires.yW] at hx
  have hrev : Circ.listOp (revB Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA s
      (Sum.inl (cLA Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l)) (loA h j (bexp l)) Rb
        nA (2 * s) kD))) *
      (((List.finRange s).map (sixL M q Rb nA (trB s) (tabF t kids))).prod * E) =
      ((List.finRange s).map (sixL M q Rb nA (trB s)
        fun i => tabS (t i) (t i.rev) kD kids)).prod * E := by
    have htab : tabR (tabF t kids) kD = fun i => tabS (t i) (t i.rev) kD kids :=
      funext (tabR_tabF t kids kD)
    rw [← Matrix.mul_assoc, revB_sixL, htab, Matrix.mul_assoc,
      revB_mul_clean _ hcw E fun z k' hz => slotCond_clean z (hE z k' hz)]
  exact RecordsAre.ofList_seq (h2.congr_in hrev.symm)

variable (l M q h j Rb) in
/-- **One packed parent supplying all colours of an invocation, with the coherent reversal**: the
compact packed supply of the colours' forward tables on `2 s` triples, then the time slots. -/
noncomputable def fedRevC (t : Fin s → Fin h → Bool)
    (kids : Bits (Fin (Lx + g + k)) → Bits (FW h j) → Bits (FW h j) → Bits (Fin (KL l)))
    (kD : Fin (Lx + g + k)) (encG : Bits (Fin g) ≃ Fin M) (enc : Bits (Fin k) ≃ Fin q × Fin q)
    (m' : Fin M → Fin (nEv q (2 * s)) → Fin Rb × Fin Rb) (rt : Router Rb (nEv q (2 * s))) :
    Circ (PFWA Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb (BatchW.ancN rt.k Rb) (2 * s)) :=
  ((pSupA (tabB (tabF t kids)) encG enc m' rt).map Sum.inl).seq
    (revCoreC l M q h j Rb (BatchW.ancN rt.k Rb) t kids kD)

/-- The supply's conditions on the rows: clean routing work, stored registers, entry and group
indicators, parent register, correction workspace and bank scratch. -/
def SupCond (rt : Router Rb (nEv q (2 * s)))
    (z : Bits (PFWA Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb (BatchW.ancN rt.k Rb) (2 * s))) :
    Prop :=
  (pWA Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l)) (loA h j (bexp l)) Rb
      (BatchW.ancN rt.k Rb) (2 * s)).Clean (z ∘ Sum.inl) ∧
    (∀ p, z (Sum.inl ((pWA Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l))
      (loA h j (bexp l)) Rb (BatchW.ancN rt.k Rb) (2 * s)).pI p)) = false) ∧
    (∀ a, z (Sum.inl (gIA Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l))
      (loA h j (bexp l)) Rb (BatchW.ancN rt.k Rb) (2 * s) a)) = false) ∧
    z ∘ Sum.inl ∘ pRA Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l))
      (loA h j (bexp l)) Rb (BatchW.ancN rt.k Rb) (2 * s) = bzero ∧
    (∀ a, z (Sum.inl (pEA Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l))
      (loA h j (bexp l)) Rb (BatchW.ancN rt.k Rb) (2 * s) a)) = false) ∧
    z (Sum.inl (pTA Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l))
      (loA h j (bexp l)) Rb (BatchW.ancN rt.k Rb) (2 * s))) = false ∧
    BatchW.Clean (z ∘ Sum.inl ∘ qFA Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l))
      (loA h j (bexp l)) Rb (BatchW.ancN rt.k Rb) (2 * s))

variable (M q Rb) in
/-- The parent's pending state: the packed matrix of the forward tables, selected by the outer
label, on the parent register. -/
noncomputable def parentIn (t : Fin s → Fin h → Bool)
    (kids : Bits (Fin (Lx + g + k)) → Bits (FW h j) → Bits (FW h j) → Bits (Fin (KL l)))
    (encG : Bits (Fin g) ≃ Fin M) (enc : Bits (Fin k) ≃ Fin q × Fin q)
    (m' : Fin M → Fin (nEv q (2 * s)) → Fin Rb × Fin Rb) (rt : Router Rb (nEv q (2 * s))) :
    Op (PFWA Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb (BatchW.ancN rt.k Rb) (2 * s)) :=
  liftOp Sum.inl (selQ (pWA Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l))
      (loA h j (bexp l)) Rb (BatchW.ancN rt.k Rb) (2 * s)).labX
      (pRA Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l)) (loA h j (bexp l)) Rb
        (BatchW.ancN rt.k Rb) (2 * s))
      (packedQ (wd_pos (hiA h j (bexp l)) (loA h j (bexp l)) (KL l))
        (pGrpA (tabB (tabF t kids)) encG enc) m') *
    Circ.listOp (Circ.hReg (pRA Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l))
      (loA h j (bexp l)) Rb (BatchW.ancN rt.k Rb) (2 * s))))

/-- **The supply of the forward pending states of all colours.** -/
theorem records_supF (t : Fin s → Fin h → Bool)
    (kids : Bits (Fin (Lx + g + k)) → Bits (FW h j) → Bits (FW h j) → Bits (Fin (KL l)))
    (encG : Bits (Fin g) ≃ Fin M) (enc : Bits (Fin k) ≃ Fin q × Fin q)
    (m' : Fin M → Fin (nEv q (2 * s)) → Fin Rb × Fin Rb) (hm : IsBank m')
    (rt : Router Rb (nEv q (2 * s))) (hrt : BatchW.Tests m' rt)
    {Kc : Type*} [Fintype Kc] [DecidableEq Kc]
    {E₀ : Matrix (Bits (PFWA Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb (BatchW.ancN rt.k Rb)
      (2 * s))) Kc ℂ}
    (hE : ∀ z k', E₀ z k' ≠ 0 → SupCond rt z) :
    RecordsAre ((pSupA (bexp := bexp l) (m := gridExp l) (tabB (tabF t kids)) encG enc m' rt).map
        Sum.inl)
      (parentIn M q Rb t kids encG enc m' rt * E₀)
      (((List.finRange s).map (sixL M q Rb (BatchW.ancN rt.k Rb) (trB s) (tabF t kids))).prod * E₀)
      1 (teleWeights (Rb * LeafCall.wd (hiA h j (bexp l)) (loA h j (bexp l)) (KL l))) := by
  have h1 := RecordsAre.map_of Sum.inl_injective
    (fun E' hE' => records_pSupA (bexp := bexp l) (m := gridExp l) (tabB (tabF t kids)) encG enc m'
      hm rt hrt (lB_perm s) (E := E') hE') E₀ hE
  rw [lB, liftOp_slots_prod (tabB (tabF t kids)) (tabF t kids) (trB s)
    (fun i b => tabB_trB (tabF t kids) i b)] at h1
  exact h1

/-- **The records of one packed parent supplying all colours, with the coherent reversal.** On
inputs whose rows satisfy the supply's conditions and `SlotCond`, the circuit takes the parent's
pending state (prepared from the forward tables) to the product of the time slots' colour
operations, slot `i` applying the colour `colSel (t i) (t i.rev) kD` of the label (slot `0`
first), with the records `teleWeights (R w + 6 s w)`. -/
theorem records_fedRev (F : SeedFamily l) (hl : 4095 ≤ l) (t : Fin s → Fin h → Bool)
    (kids : Bits (Fin (Lx + g + k)) → Bits (FW h j) → Bits (FW h j) → Bits (Fin (KL l)))
    (kD : Fin (Lx + g + k)) (encG : Bits (Fin g) ≃ Fin M) (enc : Bits (Fin k) ≃ Fin q × Fin q)
    (m' : Fin M → Fin (nEv q (2 * s)) → Fin Rb × Fin Rb) (hm : IsBank m')
    (rt : Router Rb (nEv q (2 * s))) (hrt : BatchW.Tests m' rt)
    {Kc : Type*} [Fintype Kc] [DecidableEq Kc]
    {E₀ : Matrix (Bits (PFWA Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb (BatchW.ancN rt.k Rb)
      (2 * s))) Kc ℂ}
    (hE : ∀ z k', E₀ z k' ≠ 0 → SupCond rt z ∧ SlotCond (l := l) s z) :
    RecordsAre (fedRevC l M q h j Rb t kids kD encG enc m' rt)
      (parentIn M q Rb t kids encG enc m' rt * E₀)
      (slotOps M q Rb (BatchW.ancN rt.k Rb) F hl t kids kD * E₀)
      1 (teleWeights (Rb * LeafCall.wd (hiA h j (bexp l)) (loA h j (bexp l)) (KL l) +
        6 * LeafCall.wd (hiA h j (bexp l)) (loA h j (bexp l)) (KL l) * s)) := by
  have h1 := records_supF t kids encG enc m' hm rt hrt fun z k' hz => (hE z k' hz).1
  have h2 := records_revCore F hl t kids kD E₀ fun z k' hz => (hE z k' hz).2
  have h3 := h1.seq h2
  rw [teleWeights_seq, Matrix.one_mul] at h3
  exact h3

end Inv

end Colour

end Graded
