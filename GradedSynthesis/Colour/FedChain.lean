import GradedSynthesis.Colour.FedAll

/-!
# All colours of one invocation from one packed parent

The colours of a list run one after another on the layout `PFWA … H`, colour `i` on the
triples `tr i false` (loads) and `tr i true` (erasures). A colour operation changes only the
node's wires, which no admissibility condition of a colour reads, and it commutes with the
pending states of the other colours. So each colour consumes its six pending states while the
others wait, and the chain applies the colour operations in the order of the list, with the
records `teleWeights (6 w)` per colour (`records_chain`).
-/

open Matrix

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 16384

namespace Graded

namespace Colour

open Prog SelLeaf Supply Bank Parity

/-! ### The node's wires -/

section NodGen

/-- **A selected operator changes only the selected register.** -/
lemma pres_selOpG {Lw R : Type*} [Fintype Lw] [DecidableEq Lw] [Fintype R] [DecidableEq R]
    (W : Bits Lw → Op R) : Supply.Pres (selOpG W) (fun v => ∃ u, Sum.inr u = v) := by
  intro z z' hz v hv
  simp only [selOpG, Matrix.of_apply] at hz
  split_ifs at hz with h
  · rcases v with a | u
    · exact congrFun h a
    · exact absurd ⟨u, rfl⟩ hv
  · exact absurd rfl hz

variable {bexp m K L h j : ℕ} {C : Type} [Fintype C] [DecidableEq C]

/-- **A colour operation changes only the node's wires.** -/
lemma pres_colT (Uf : Bits (Fin L) → Bits (FW h j) → Bits (FW h j) → Op (LW m ⊕ Fin bexp))
    (t : Fin h → Bool) :
    Supply.Pres (colT bexp m K L h j C Uf t)
      (fun v => ∃ u, nodC bexp m K L h j C 23 (2 * h) (nW h j m) u = v) := by
  unfold colT
  refine pres_mono' (pres_liftOp Sum.inl_injective (pres_selOpG _)) ?_
  rintro v ⟨a, ⟨u, rfl⟩, rfl⟩
  exact ⟨u, rfl⟩

variable {ah al : ℕ}

/-- **The good-input conditions of a call read neither its leaf data nor its address.** -/
lemma indep_good_adr {G : Bits (SW bexp m K L ah al C) → Prop} (hG : ReadsLC G) :
    Indep (fun v : SW bexp m K L ah al C => (∃ x, qW x = v) ∨
        (∃ a, (.inr (.inr (.inl a)) : SW bexp m K L ah al C) = v) ∨
        ∃ a, (.inr (.inr (.inr (.inl a))) : SW bexp m K L ah al C) = v)
      (fun y => Good y ∧ G y) := by
  intro z z' h
  have hq : ∀ v : SW bexp m K L ah al C, (∀ x, qW x ≠ v) →
      (∀ a, (.inr (.inr (.inl a)) : SW bexp m K L ah al C) ≠ v) →
      (∀ a, (.inr (.inr (.inr (.inl a))) : SW bexp m K L ah al C) ≠ v) → z v = z' v :=
    fun v h1 h2 h3 => h v fun hv => by
      rcases hv with ⟨x, hx⟩ | ⟨a, ha⟩ | ⟨a, ha⟩
      exacts [h1 x hx, h2 a ha, h3 a ha]
  have h1 : ∀ k, z ((W false).dst k) = z' ((W false).dst k) := fun k =>
    hq _ (fun x => by wires2) (fun a => by wires2) (fun a => by wires2)
  have h2 : ∀ τ, z (tmpW τ) = z' (tmpW τ) := fun τ =>
    hq _ (fun x => by wires2) (fun a => by wires2) (fun a => by wires2)
  have h3 : ∀ t, z ((W false).pa t) = z' ((W false).pa t) := fun t =>
    hq _ (fun x => by wires2) (fun a => by wires2) (fun a => by wires2)
  have h4 : ∀ t, z ((W false).pb t) = z' ((W false).pb t) := fun t =>
    hq _ (fun x => by wires2) (fun a => by wires2) (fun a => by wires2)
  have h5 : ∀ β, z ((W false).ind β) = z' ((W false).ind β) := fun β =>
    hq _ (fun x => by wires2) (fun a => by wires2) (fun a => by wires2)
  have h6 : z ∘ (W false).res = z' ∘ (W false).res :=
    funext fun k => hq _ (fun x => by wires2) (fun a => by wires2) (fun a => by wires2)
  have h7 : z ∘ (W true).res = z' ∘ (W true).res :=
    funext fun k => hq _ (fun x => by wires2) (fun a => by wires2) (fun a => by wires2)
  have h8 : G z = G z' := hG z z'
    (fun i => hq _ (fun x => by wires2) (fun a => by wires2) (fun a => by wires2))
    (fun c => hq _ (fun x => by wires2) (fun a => by wires2) (fun a => by wires2))
  simp only [Good, XorLk.Wires.Clean, h1, h2, h3, h4, h5, h6, h7, h8]

/-- The call's wires among the node's wires are its leaf data and its address. -/
lemma callC_nod {n1 n2 n3 : ℕ} (d : Fin 3) (v : SW bexp m K L (hiA h j bexp) (loA h j bexp) C)
    (u : WN h j (LW m) ⊕ DQ h j (Fin bexp))
    (hv : callC (n1 := n1) (n2 := n2) (n3 := n3) d v = nodC bexp m K L h j C n1 n2 n3 u) :
    (∃ x, qW x = v) ∨
      (∃ a, (.inr (.inr (.inl a)) : SW bexp m K L (hiA h j bexp) (loA h j bexp) C) = v) ∨
      ∃ a, (.inr (.inr (.inr (.inl a))) : SW bexp m K L (hiA h j bexp) (loA h j bexp) C) = v := by
  rcases v with (((μ | k | w | x) | τ) | c) | (i | a | a | t | t | β | k | k)
  · simp [callC, nodC, muC] at hv
  · simp [callC, nodC, scC] at hv
  · exact Or.inl ⟨.inl w, rfl⟩
  · exact Or.inl ⟨.inr x, rfl⟩
  · simp [callC, nodC, scC] at hv
  · simp [callC, nodC, scC] at hv
  · simp [callC, nodC, labC] at hv
  · exact Or.inr (Or.inl ⟨a, rfl⟩)
  · exact Or.inr (Or.inr ⟨a, rfl⟩)
  · simp [callC, nodC, scC] at hv
  · simp [callC, nodC, scC] at hv
  · simp [callC, nodC, scC] at hv
  · simp [callC, nodC, resC] at hv
  · simp [callC, nodC, resC] at hv

/-- **The admissibility of a colour input does not read the node's wires.** -/
lemma indep_admC :
    Indep (fun v => ∃ u, nodC bexp m K L h j (Bits (Fin L) ⊕ Unit) 23 (2 * h) (nW h j m) u = v)
      (AdmC (GoodInd (labW (bexp := bexp) (m := m) (K := K) (ah := hiA h j bexp)
        (al := loA h j bexp) (C := Bits (Fin L) ⊕ Unit) (L := L)) eInd tInd)) := by
  intro z z' hzz
  have h1 : ∀ v, z (l1C bexp m K L h j (Bits (Fin L) ⊕ Unit) 23 (2 * h) (nW h j m) v) =
      z' (l1C bexp m K L h j (Bits (Fin L) ⊕ Unit) 23 (2 * h) (nW h j m) v) := fun v =>
    hzz _ (by rintro ⟨u, hu⟩; simp [nodC, l1C] at hu)
  have h2 : ∀ v, z (l2C bexp m K L h j (Bits (Fin L) ⊕ Unit) 23 (2 * h) (nW h j m) v) =
      z' (l2C bexp m K L h j (Bits (Fin L) ⊕ Unit) 23 (2 * h) (nW h j m) v) := fun v =>
    hzz _ (by rintro ⟨u, hu⟩; simp [nodC, l2C] at hu)
  have h3 : ∀ v, z (l3C bexp m K L h j (Bits (Fin L) ⊕ Unit) 23 (2 * h) (nW h j m) v) =
      z' (l3C bexp m K L h j (Bits (Fin L) ⊕ Unit) 23 (2 * h) (nW h j m) v) := fun v =>
    hzz _ (by rintro ⟨u, hu⟩; simp [nodC, l3C] at hu)
  have h4 : ∀ i, z (muC bexp m K L h j (Bits (Fin L) ⊕ Unit) 23 (2 * h) (nW h j m) i) =
      z' (muC bexp m K L h j (Bits (Fin L) ⊕ Unit) 23 (2 * h) (nW h j m) i) := fun i =>
    hzz _ (by rintro ⟨u, hu⟩; simp [nodC, muC] at hu)
  have hG : ∀ d : Fin 3,
      (Good (z ∘ callC (n1 := 23) (n2 := 2 * h) (n3 := nW h j m) d) ∧
        GoodInd labW eInd tInd (z ∘ callC (n1 := 23) (n2 := 2 * h) (n3 := nW h j m) d)) =
      (Good (z' ∘ callC (n1 := 23) (n2 := 2 * h) (n3 := nW h j m) d) ∧
        GoodInd labW eInd tInd (z' ∘ callC (n1 := 23) (n2 := 2 * h) (n3 := nW h j m) d)) :=
    fun d => indep_good_adr readsLC_goodInd _ _ fun v hv => hzz _ fun ⟨u, hu⟩ =>
      hv (callC_nod d v u hu.symm)
  unfold AdmC CleanA
  simp only [h1, h2, h3, h4, hG]

end NodGen

/-! ### The placed colours and the other colours' pending states -/

section Placed

variable {Lx g k M q bexp m K h j Rb nA H : ℕ} {tr : Bool → Fin H}

/-- A persistent wire of a placed colour is not a resource slot. -/
lemma pfPA_ne_yW (x : PP bexp m (Lx + g + k) h j) (c : Fin H) (d : Fin 3)
    (β : Fin (LeafCall.wd (hiA h j bexp) (loA h j bexp) K + LeafCall.wd (hiA h j bexp) (loA h j bexp) K)) :
    pfPA Lx g k M q bexp m K h j Rb nA H x ≠
      .inl ((pWA Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA H).yW c d β) := by
  intro hx
  rcases x with ((i | s | i) | ((c' | u | (e | u) | w) | (u | v | x))) <;>
  simp_all [pfPA, cLA, shFA, owFA, Wires.yW]

/-- **A placed colour touches only its own two triples' slots.** -/
lemma pfCA_ne_yW (x : CWp Lx g k bexp m K h j) (c : Fin H) (hc : ∀ b, tr b ≠ c) (d : Fin 3)
    (β : Fin (LeafCall.wd (hiA h j bexp) (loA h j bexp) K + LeafCall.wd (hiA h j bexp) (loA h j bexp) K)) :
    pfCA Lx g k M q bexp m K h j Rb nA H tr x ≠
      .inl ((pWA Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA H).yW c d β) := by
  rcases x with x | y
  · exact pfPA_ne_yW x c d β
  · intro hx
    rcases y with (((k' | τ) | (c' | t | t | β')) | (i | ⟨d', b, β'⟩ | v | v | v))
    case inr.inr.inr.inl => exact hc b (by simp [pfCA, pfAA, Wires.yW] at hx; exact hx.1)
    all_goals simp_all [pfCA, pfAA, shFA, owFA, Wires.yW]

/-- The label of the packed layout is not a node wire of a placed colour. -/
lemma pfPA_nod_ne_cLA (u : WN h j (LW m) ⊕ DQ h j (Fin bexp)) (i : Fin (Lx + g + k)) :
    pfPA Lx g k M q bexp m K h j Rb nA H (.inr u) ≠
      .inl (cLA Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA H i) := by
  intro hx
  rcases u with ((c' | u | (e | u) | w) | (u | v | x)) <;>
  simp_all [pfPA, cLA, shFA, owFA]

/-- The node wires of a placed colour are its persistent node wires, whatever its triples. -/
lemma pfCA_nod (u : WN h j (LW m) ⊕ DQ h j (Fin bexp)) :
    pfCA Lx g k M q bexp m K h j Rb nA H tr
        (nodC bexp m K (Lx + g + k) h j (CcP Lx g k) 23 (2 * h) (nW h j m) u) =
      pfPA Lx g k M q bexp m K h j Rb nA H (.inr u) := rfl

/-- **A placed operator changing only the node's wires changes only the node's wires.** -/
lemma pres_placedA (htr : Function.Injective tr) (X : Op (CWp Lx g k bexp m K h j))
    (hX : Supply.Pres X (fun v => ∃ u, nodC bexp m K (Lx + g + k) h j (CcP Lx g k) 23 (2 * h)
      (nW h j m) u = v)) :
    Supply.Pres (liftOp (pfCA Lx g k M q bexp m K h j Rb nA H tr) X)
      (fun v => ∃ u, pfPA Lx g k M q bexp m K h j Rb nA H (.inr u) = v) := by
  refine pres_mono' (pres_liftOp (pfC_injectiveA htr) hX) ?_
  rintro v ⟨a, ⟨u, rfl⟩, rfl⟩
  exact ⟨u, rfl⟩

/-- **A placed colour operation changes only the node's wires.** -/
lemma pres_colTA (htr : Function.Injective tr)
    (Uf : Bits (Fin (Lx + g + k)) → Bits (FW h j) → Bits (FW h j) → Op (LW m ⊕ Fin bexp))
    (t : Fin h → Bool) :
    Supply.Pres (liftOp (pfCA Lx g k M q bexp m K h j Rb nA H tr)
        (colT bexp m K (Lx + g + k) h j (CcP Lx g k) Uf t))
      (fun v => ∃ u, pfPA Lx g k M q bexp m K h j Rb nA H (.inr u) = v) :=
  pres_placedA htr _ (pres_colT Uf t)

/-- **A placed pending state changes only its slot.** -/
lemma pres_pendA {A : ℕ} (gg : Bits (Fin A) → Matrix (Fin (LeafCall.wd (hiA h j bexp)
      (loA h j bexp) K)) (Fin (LeafCall.wd (hiA h j bexp) (loA h j bexp) K)) (ZMod 2))
    (b : Fin A → PCWA Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA H)
    (cd : Fin H × Fin 3) :
    Supply.Pres (liftOp (Sum.inl : _ → PFWA Lx g k M q bexp m K h j Rb nA H)
        ((pWA Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA H).pendC gg b cd))
      (fun v => ∃ β, (Sum.inl ((pWA Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA H).yW
        cd.1 cd.2 β) : PFWA Lx g k M q bexp m K h j Rb nA H) = v) := by
  unfold Wires.pendC
  rw [liftOp_mul Sum.inl_injective, liftOp_selQ Sum.inl_injective, liftOp_hReg Sum.inl_injective]
  unfold selQ
  exact pres_mul' (pres_mono_id _ _)
    (pres_mono' (pres_of_frame (frame_hReg _)) fun v ⟨β, hβ⟩ => ⟨β, hβ⟩)

/-- **The six placed pending states of a colour change only its two triples' slots.** -/
lemma pres_sixTA {A : ℕ} (gg : Bits (Fin A) → Matrix (Fin (LeafCall.wd (hiA h j bexp)
      (loA h j bexp) K)) (Fin (LeafCall.wd (hiA h j bexp) (loA h j bexp) K)) (ZMod 2))
    (b : Fin A → PCWA Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA H)
    (tr' : Bool → Fin H) :
    Supply.Pres (liftOp (Sum.inl : _ → PFWA Lx g k M q bexp m K h j Rb nA H)
        ((pWA Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA H).sixT gg b tr'))
      (fun v => ∃ bb d β, (Sum.inl ((pWA Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA
        H).yW (tr' bb) d β) : PFWA Lx g k M q bexp m K h j Rb nA H) = v) := by
  have hp : ∀ bb d, Supply.Pres (liftOp (Sum.inl : _ → PFWA Lx g k M q bexp m K h j Rb nA H)
      ((pWA Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA H).pendC gg b (tr' bb, d)))
      (fun v => ∃ bb d β, (Sum.inl ((pWA Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA
        H).yW (tr' bb) d β) : PFWA Lx g k M q bexp m K h j Rb nA H) = v) :=
    fun bb d => pres_mono' (pres_pendA gg b _) fun v ⟨β, hβ⟩ => ⟨bb, d, β, hβ⟩
  unfold Wires.sixT
  simp only [liftOp_mul Sum.inl_injective]
  exact pres_mul' (hp _ _) (pres_mul' (hp _ _) (pres_mul' (hp _ _) (pres_mul' (hp _ _)
    (pres_mul' (hp _ _) (hp _ _)))))

/-- **A placed operator changing only the node's wires commutes with a pending state of another
triple.** -/
lemma comm_placed_pendA (htr : Function.Injective tr) (X : Op (CWp Lx g k bexp m K h j))
    (hX : Supply.Pres X (fun v => ∃ u, nodC bexp m K (Lx + g + k) h j (CcP Lx g k) 23 (2 * h)
      (nW h j m) u = v))
    {A : ℕ} (gg : Bits (Fin A) → Matrix (Fin (LeafCall.wd (hiA h j bexp)
      (loA h j bexp) K)) (Fin (LeafCall.wd (hiA h j bexp) (loA h j bexp) K)) (ZMod 2))
    (b : Fin A → PCWA Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA H)
    (hb : ∀ i u, pfPA Lx g k M q bexp m K h j Rb nA H (.inr u) ≠ Sum.inl (b i))
    (c : Fin H) (hc : ∀ b', tr b' ≠ c) (d : Fin 3) :
    Commute (liftOp (pfCA Lx g k M q bexp m K h j Rb nA H tr) X)
      (liftOp (Sum.inl : _ → PFWA Lx g k M q bexp m K h j Rb nA H)
        ((pWA Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA H).pendC gg b (c, d))) := by
  unfold Wires.pendC
  rw [liftOp_mul Sum.inl_injective, liftOp_selQ Sum.inl_injective, liftOp_hReg Sum.inl_injective]
  refine Commute.mul_right ?_ ?_
  · unfold selQ
    refine (comm_mono_id_of_pres (pres_placedA htr X hX) ?_).symm
    intro z z' hzz
    have e1 : z ∘ (Sum.inl ∘ b) = z' ∘ (Sum.inl ∘ b) :=
      funext fun i => hzz _ fun ⟨u, hu⟩ => hb i u hu
    have e2 : z ∘ (Sum.inl ∘ (pWA Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA H).yW
        (c, d).1 (c, d).2) = z' ∘ (Sum.inl ∘ (pWA Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp)
          Rb nA H).yW (c, d).1 (c, d).2) :=
      funext fun β => hzz _ fun ⟨u, hu⟩ => pfPA_ne_yW (.inr u) c d β hu
    simp only [e1, e2]
  · exact comm_liftOp_hReg (pfC_injectiveA htr) _ _ fun a β => pfCA_ne_yW a c hc d β

/-- **A placed operator changing only the node's wires commutes with the six pending states of
another colour.** -/
lemma comm_placed_sixTA (htr : Function.Injective tr) (X : Op (CWp Lx g k bexp m K h j))
    (hX : Supply.Pres X (fun v => ∃ u, nodC bexp m K (Lx + g + k) h j (CcP Lx g k) 23 (2 * h)
      (nW h j m) u = v))
    {A : ℕ} (gg : Bits (Fin A) → Matrix (Fin (LeafCall.wd (hiA h j bexp)
      (loA h j bexp) K)) (Fin (LeafCall.wd (hiA h j bexp) (loA h j bexp) K)) (ZMod 2))
    (b : Fin A → PCWA Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA H)
    (hb : ∀ i u, pfPA Lx g k M q bexp m K h j Rb nA H (.inr u) ≠ Sum.inl (b i))
    (tr' : Bool → Fin H) (hd : ∀ b₁ b₂, tr b₁ ≠ tr' b₂) :
    Commute (liftOp (pfCA Lx g k M q bexp m K h j Rb nA H tr) X)
      (liftOp (Sum.inl : _ → PFWA Lx g k M q bexp m K h j Rb nA H)
        ((pWA Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA H).sixT gg b tr')) := by
  have hc : ∀ (bb : Bool) (d : Fin 3), Commute (liftOp (pfCA Lx g k M q bexp m K h j Rb nA H tr) X)
      (liftOp (Sum.inl : _ → PFWA Lx g k M q bexp m K h j Rb nA H)
        ((pWA Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA H).pendC gg b (tr' bb, d))) :=
    fun bb d => comm_placed_pendA htr X hX gg b hb _ (fun b₁ => hd b₁ bb) d
  unfold Wires.sixT
  simp only [liftOp_mul Sum.inl_injective]
  exact (hc _ _).mul_right ((hc _ _).mul_right ((hc _ _).mul_right ((hc _ _).mul_right
    ((hc _ _).mul_right (hc _ _)))))

/-- **The decoder of the call label commutes with the six pending states of a colour.** -/
lemma comm_fDec_sixTA
    (tab : Bits (Fin (Lx + g + k)) → Bits (Fin (hiA h j bexp)) → Bits (Fin (loA h j bexp)) →
      Bits (Fin K)) (tr' : Bool → Fin H) :
    Commute (Circ.listOp (fDecA Lx g k M q bexp m K h j Rb nA H))
      (liftOp (Sum.inl : _ → PFWA Lx g k M q bexp m K h j Rb nA H)
        ((pWA Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA H).sixT
          (XorLk.Wires.lkF tab) (cLA Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA H) tr')) := by
  have hc : ∀ cd : Fin H × Fin 3, Commute (Circ.listOp (fDecA Lx g k M q bexp m K h j Rb nA H))
      (liftOp Sum.inl ((pWA Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA H).pendC
        (XorLk.Wires.lkF tab) (cLA Lx g k M q bexp m K (hiA h j bexp) (loA h j bexp) Rb nA H) cd)) :=
    comm_fDec_pendA _ _ (fun i a => cE_ne_cLA a i)
  unfold Wires.sixT
  simp only [liftOp_mul Sum.inl_injective]
  exact (hc _).mul_right ((hc _).mul_right ((hc _).mul_right ((hc _).mul_right
    ((hc _).mul_right (hc _)))))

end Placed

/-! ### The chain of colours -/

section Gen

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma pres_one (U : ι → Prop) : Supply.Pres (1 : Op ι) U := by
  intro z z' hz v _
  rw [Matrix.one_apply] at hz
  split_ifs at hz with h
  · rw [h]
  · exact absurd rfl hz

lemma pres_list_prod {U : ι → Prop} :
    ∀ xs : List (Op ι), (∀ X ∈ xs, Supply.Pres X U) → Supply.Pres xs.prod U
  | [], _ => by rw [List.prod_nil]; exact pres_one U
  | X :: xs, h => by
    rw [List.prod_cons]
    exact pres_mul' (h X List.mem_cons_self)
      (pres_list_prod xs fun Y hY => h Y (List.mem_cons_of_mem _ hY))

end Gen

section Chain

open Round Depth

variable {l Lx g k h j H s : ℕ}

variable (M q Rb nA : ℕ) in
/-- **The six pending states of colour `i`** on the joint layout: its two triples' slots. -/
noncomputable def sixL (tr : Fin s → Bool → Fin H)
    (tab : Fin s → Bits (Fin (Lx + g + k)) → Bits (Fin (hiA h j (bexp l))) →
      Bits (Fin (loA h j (bexp l))) → Bits (Fin (KL l))) (i : Fin s) :
    Op (PFWA Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA H) :=
  liftOp Sum.inl ((pWA Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l)) (loA h j (bexp l))
    Rb nA H).sixT (XorLk.Wires.lkF (tab i))
      (cLA Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l)) (loA h j (bexp l)) Rb nA H) (tr i))

variable (M q Rb nA : ℕ) in
/-- **The placed operation of colour `i`**: the colour operation of the leaf family of its
compact table, with its pattern `t i`. -/
noncomputable def colJ (F : SeedFamily l) (hl : 4095 ≤ l) (tr : Fin s → Bool → Fin H)
    (t : Fin s → Fin h → Bool)
    (tab : Fin s → Bits (Fin (Lx + g + k)) → Bits (Fin (hiA h j (bexp l))) →
      Bits (Fin (loA h j (bexp l))) → Bits (Fin (KL l))) (i : Fin s) :
    Op (PFWA Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA H) :=
  liftOp (pfCA Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA H (tr i))
    (colT (bexp l) (gridExp l) (KL l) (Lx + g + k) h j (CcP Lx g k)
      (famU (bexp l) (gridExp l) (KL l) (Lx + g + k) h j (tab i) fun x => decU (F := F) hl 0 x) (t i))

variable (M q Rb nA : ℕ) in
/-- **Placed colour circuits of a list, one after another**: the circuit `circ i` placed on the
triples `tr i`. -/
noncomputable def chainG (tr : Fin s → Bool → Fin H)
    (circ : Fin s → Circ (CWl l (Lx + g + k) h j)) :
    List (Fin s) → Circ (PFWA Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA H)
  | [] => Circ.stop
  | i :: cs => ((circ i).map (pfCA Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA H (tr i))).seq
      (chainG tr circ cs)

variable (M q Rb nA : ℕ) in
/-- **The colours of a list, one after another**: colour `i` with the pattern `t i` and the
compact table `tab i`, placed on the triples `tr i`. -/
noncomputable def chainC (tr : Fin s → Bool → Fin H) (t : Fin s → Fin h → Bool)
    (tab : Fin s → Bits (Fin (Lx + g + k)) → Bits (Fin (hiA h j (bexp l))) →
      Bits (Fin (loA h j (bexp l))) → Bits (Fin (KL l))) :
    List (Fin s) → Circ (PFWA Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA H) :=
  chainG M q Rb nA tr fun i => colourL l (Lx + g + k) h j (t i) (tab i)

variable {M q Rb nA : ℕ}

/-- **The records of a chain of placed colour circuits.** Let circuit `i` consume the six
pending states of the table `tabX i` and apply an operator `out i` changing only the node's
wires, with the records `teleWeights (6 w)`, on every input admissible on its placement. For
distinct colours on pairwise distinct triples and every input whose rows are admissible for each
colour, the chain takes the colours' pending states to the operators in the order of the list,
with the records `teleWeights (6 w)` per colour. -/
theorem records_chainG (tr : Fin s → Bool → Fin H)
    (htr : ∀ i b i' b', tr i b = tr i' b' → i = i' ∧ b = b')
    (circ : Fin s → Circ (CWl l (Lx + g + k) h j))
    (tabX : Fin s → Bits (Fin (Lx + g + k)) → Bits (Fin (hiA h j (bexp l))) →
      Bits (Fin (loA h j (bexp l))) → Bits (Fin (KL l)))
    (out : Fin s → Op (CWl l (Lx + g + k) h j))
    (hout : ∀ i, Supply.Pres (out i) (fun v => ∃ u, nodC (bexp l) (gridExp l) (KL l) (Lx + g + k) h j
      (CcP Lx g k) 23 (2 * h) (nW h j (gridExp l)) u = v))
    {Kc : Type*} [Fintype Kc] [DecidableEq Kc]
    (hrec : ∀ i (E : Matrix (Bits (PFWA Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA H)) Kc ℂ),
      (∀ z k', E z k' ≠ 0 → AdmC (GoodInd labW eInd tInd)
        (z ∘ pfCA Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA H (tr i))) →
      RecordsAre ((circ i).map (pfCA Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA H (tr i)))
        (liftOp (pfCA Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA H (tr i))
          (sixP (bexp l) (gridExp l) (KL l) (Lx + g + k) h j (CcP Lx g k) (tabX i)) * E)
        (liftOp (pfCA Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA H (tr i)) (out i) * E) 1
        (teleWeights (6 * LeafCall.wd (hiA h j (bexp l)) (loA h j (bexp l)) (KL l))))
    (cs : List (Fin s)) (hcs : cs.Nodup)
    (E : Matrix (Bits (PFWA Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA H)) Kc ℂ)
    (hE : ∀ z k', E z k' ≠ 0 → ∀ i ∈ cs, AdmC (GoodInd labW eInd tInd)
      (z ∘ pfCA Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA H (tr i))) :
    RecordsAre (chainG M q Rb nA tr circ cs) ((cs.map (sixL M q Rb nA tr tabX)).prod * E)
      ((cs.map fun i => liftOp (pfCA Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA H (tr i))
        (out i)).reverse.prod * E) 1
      (teleWeights (6 * LeafCall.wd (hiA h j (bexp l)) (loA h j (bexp l)) (KL l) * cs.length)) := by
  have hinj : ∀ i, Function.Injective (tr i) := fun i b b' hb => (htr i b i b' hb).2
  induction cs generalizing E with
  | nil =>
    have hzero : teleWeights 0 = [1] := by simp [teleWeights, allBits]
    simp only [List.map_nil, List.prod_nil, List.length_nil, mul_zero, hzero]
    rw [chainG, RecordsAre.stop_iff]
    simp
  | cons i cs ih =>
    have hi : i ∉ cs := (List.nodup_cons.1 hcs).1
    set O : Op (PFWA Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA H) :=
      liftOp (pfCA Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA H (tr i)) (out i) with hO
    -- the other colours' pending states change only their slots
    have hS : Supply.Pres (cs.map (sixL M q Rb nA tr tabX)).prod
        (fun v => ∃ i' ∈ cs, ∃ bb d β, (Sum.inl ((pWA Lx g k M q (bexp l) (gridExp l) (KL l)
          (hiA h j (bexp l)) (loA h j (bexp l)) Rb nA H).yW (tr i' bb) d β) :
            PFWA Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA H) = v) := by
      refine pres_list_prod _ fun X hX => ?_
      obtain ⟨i', hi', rfl⟩ := List.mem_map.1 hX
      exact pres_mono' (pres_sixTA _ _ _) fun v ⟨bb, d, β, hv⟩ => ⟨i', hi', bb, d, β, hv⟩
    -- so the rows stay admissible for colour `i`
    have hE1 : ∀ z k', ((cs.map (sixL M q Rb nA tr tabX)).prod * E) z k' ≠ 0 →
        AdmC (GoodInd labW eInd tInd)
          (z ∘ pfCA Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA H (tr i)) := by
      refine supp_mul_of_pres hS ?_ fun z k' hz => hE z k' hz i List.mem_cons_self
      intro z z' hzz
      have e : z ∘ pfCA Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA H (tr i) =
          z' ∘ pfCA Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA H (tr i) :=
        funext fun x => hzz _ fun ⟨i', hi', bb, d, β, hv⟩ =>
          pfCA_ne_yW x (tr i' bb) (fun b hb => hi ((htr i b i' bb hb).1 ▸ hi')) d β hv.symm
      show AdmC _ (z ∘ _) = AdmC _ (z' ∘ _)
      rw [e]
    have h1 := hrec i ((cs.map (sixL M q Rb nA tr tabX)).prod * E) hE1
    rw [six_matchA (hinj i)] at h1
    change RecordsAre _ (sixL M q Rb nA tr tabX i * _) (O * _) _ _ at h1
    -- the operator changes only the node's wires: the rows stay admissible
    have hE2 : ∀ z k', (O * E) z k' ≠ 0 → ∀ i' ∈ cs,
        AdmC (GoodInd labW eInd tInd)
          (z ∘ pfCA Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA H (tr i')) := by
      refine supp_mul_of_pres (pres_placedA (hinj i) _ (hout i)) ?_
        fun z k' hz i' hi' => hE z k' hz i' (List.mem_cons_of_mem _ hi')
      intro z z' hzz
      have e : ∀ i', AdmC (GoodInd labW eInd tInd)
          (z ∘ pfCA Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA H (tr i')) =
          AdmC (GoodInd labW eInd tInd)
            (z' ∘ pfCA Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA H (tr i')) :=
        fun i' => indep_admC _ _ fun v hv => hzz _ fun ⟨u, hu⟩ =>
          hv ⟨u, pfC_injectiveA (hinj i') ((pfCA_nod u).trans hu)⟩
      simp only [e]
    have h2 := ih hcs.tail (O * E) hE2
    -- the operator commutes with the other colours' pending states
    have hcomm : O * (cs.map (sixL M q Rb nA tr tabX)).prod =
        (cs.map (sixL M q Rb nA tr tabX)).prod * O := by
      refine (Commute.list_prod_right _ _ fun X hX => ?_).eq
      obtain ⟨i', hi', rfl⟩ := List.mem_map.1 hX
      exact comm_placed_sixTA (hinj i) _ (hout i) _ _ (fun i₀ u => pfPA_nod_ne_cLA u i₀) (tr i')
        fun b₁ b₂ hb => hi ((htr i b₁ i' b₂ hb).1 ▸ hi')
    have h1' := h1.congr_out (E₁ := (cs.map (sixL M q Rb nA tr tabX)).prod * (O * E)) (V₁ := 1) (by
      rw [Matrix.mul_one, Matrix.mul_one, ← Matrix.mul_assoc, hcomm, Matrix.mul_assoc])
    have h3 := h1'.seq h2
    rw [Matrix.mul_one, teleWeights_seq] at h3
    have e1 : ((i :: cs).map (sixL M q Rb nA tr tabX)).prod * E =
        sixL M q Rb nA tr tabX i * ((cs.map (sixL M q Rb nA tr tabX)).prod * E) := by
      rw [List.map_cons, List.prod_cons, Matrix.mul_assoc]
    have e2 : ((i :: cs).map fun i => liftOp (pfCA Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA H
        (tr i)) (out i)).reverse.prod * E =
        (cs.map fun i => liftOp (pfCA Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA H (tr i))
          (out i)).reverse.prod * (O * E) := by
      rw [List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton, Matrix.mul_assoc]
    have e3 : 6 * LeafCall.wd (hiA h j (bexp l)) (loA h j (bexp l)) (KL l) * (i :: cs).length =
        6 * LeafCall.wd (hiA h j (bexp l)) (loA h j (bexp l)) (KL l) +
          6 * LeafCall.wd (hiA h j (bexp l)) (loA h j (bexp l)) (KL l) * cs.length := by
      rw [List.length_cons]; ring
    rw [e1, e2, e3, chainG]
    exact h3

/-- **The records of a chain of colours.** For distinct colours on pairwise distinct triples and
every input whose rows are admissible for each colour on its placement, the chain takes the
colours' pending states to the colour operations in the order of the list, with the records
`teleWeights (6 w)` per colour. -/
theorem records_chain (F : SeedFamily l) (hl : 4095 ≤ l) (tr : Fin s → Bool → Fin H)
    (htr : ∀ i b i' b', tr i b = tr i' b' → i = i' ∧ b = b') (t : Fin s → Fin h → Bool)
    (tab : Fin s → Bits (Fin (Lx + g + k)) → Bits (Fin (hiA h j (bexp l))) →
      Bits (Fin (loA h j (bexp l))) → Bits (Fin (KL l)))
    {Kc : Type*} [Fintype Kc] [DecidableEq Kc] (cs : List (Fin s)) (hcs : cs.Nodup)
    (E : Matrix (Bits (PFWA Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA H)) Kc ℂ)
    (hE : ∀ z k', E z k' ≠ 0 → ∀ i ∈ cs, AdmC (GoodInd labW eInd tInd)
      (z ∘ pfCA Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA H (tr i))) :
    RecordsAre (chainC M q Rb nA tr t tab cs) ((cs.map (sixL M q Rb nA tr tab)).prod * E)
      ((cs.map (colJ M q Rb nA F hl tr t tab)).reverse.prod * E) 1
      (teleWeights (6 * LeafCall.wd (hiA h j (bexp l)) (loA h j (bexp l)) (KL l) * cs.length)) := by
  have hinj : ∀ i, Function.Injective (tr i) := fun i b b' hb => (htr i b i b' hb).2
  exact records_chainG tr htr _ tab _ (fun i => pres_colT _ (t i))
    (fun i E hE' => colourL_records F hl (t i) (tab i) (pfC_injectiveA (hinj i)) E hE') cs hcs E hE

end Chain

/-! ### The bundles of triples -/

section Bundles

/-- **The triples of colour `i`**: `2i` for the loads and `2i + 1` for the erasures. -/
def trB (s : ℕ) (i : Fin s) (b : Bool) : Fin (2 * s) :=
  ⟨2 * i + b.toNat, by have := i.2; have := Bool.toNat_le b; omega⟩

lemma trB_inj {s : ℕ} (i : Fin s) (b : Bool) (i' : Fin s) (b' : Bool)
    (h : trB s i b = trB s i' b') : i = i' ∧ b = b' := by
  have h' := congrArg Fin.val h
  simp only [trB] at h'
  cases b <;> cases b' <;> simp only [Bool.toNat_false, Bool.toNat_true, add_zero] at h'
  · exact ⟨Fin.ext (by omega), rfl⟩
  · exact absurd h' (by omega)
  · exact absurd h' (by omega)
  · exact ⟨Fin.ext (by omega), rfl⟩

/-- The table of a triple: that of its colour. -/
def tabB {s : ℕ} {α : Type*} (tab : Fin s → α) (c : Fin (2 * s)) : α :=
  tab ⟨c / 2, by omega⟩

lemma tabB_trB {s : ℕ} {α : Type*} (tab : Fin s → α) (i : Fin s) (b : Bool) :
    tabB tab (trB s i b) = tab i := by
  unfold tabB trB
  congr 1
  ext
  simp only
  have := Bool.toNat_le b
  omega

/-- The six slots of the triples `tr' false` and `tr' true`, in the order of consumption. -/
def slotsB {H : ℕ} (tr' : Bool → Fin H) : List (Fin H × Fin 3) :=
  [(tr' false, 0), (tr' true, 0), (tr' false, 1), (tr' true, 1), (tr' false, 2), (tr' true, 2)]

lemma mem_slotsB {H : ℕ} {tr' : Bool → Fin H} {cd : Fin H × Fin 3} :
    cd ∈ slotsB tr' ↔ ∃ b, cd.1 = tr' b := by
  rcases cd with ⟨c, d⟩
  simp only [slotsB, List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false]
  constructor
  · rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩) <;> exact ⟨_, h⟩
  · rintro ⟨b, rfl⟩
    fin_cases d <;> cases b <;> simp

lemma slotsB_nodup {H : ℕ} {tr' : Bool → Fin H} (h : tr' false ≠ tr' true) :
    (slotsB tr').Nodup := by
  simp [slotsB, h, h.symm]

/-- **All slots, bundled by colour.** -/
def lB (s : ℕ) : List (Fin (2 * s) × Fin 3) := (List.finRange s).flatMap fun i => slotsB (trB s i)

lemma lB_nodup (s : ℕ) : (lB s).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun i _ => slotsB_nodup fun h => ?_, ?_⟩
  · have := (trB_inj i false i true h).2
    simp at this
  · refine (List.nodup_finRange s).pairwise_of_forall_ne fun i _ i' _ hii' => ?_
    intro cd h1 h2
    obtain ⟨b, hb⟩ := mem_slotsB.1 h1
    obtain ⟨b', hb'⟩ := mem_slotsB.1 h2
    exact hii' (trB_inj i b i' b' (hb.symm.trans hb')).1

/-- **The bundled slots are all the slots.** -/
lemma lB_perm (s : ℕ) : (lB s).Perm (Wires.allSlots (2 * s)) := by
  rw [List.perm_ext_iff_of_nodup (lB_nodup s) (Wires.allSlots_nodup _)]
  rintro ⟨c, d⟩
  simp only [Wires.mem_allSlots, iff_true]
  simp only [lB, List.mem_flatMap, List.mem_finRange, true_and]
  refine ⟨⟨c / 2, by omega⟩, mem_slotsB.2 ⟨decide (c.val % 2 = 1), ?_⟩⟩
  apply Fin.ext
  simp only [trB]
  by_cases hc : c.val % 2 = 1 <;> simp [hc] <;> omega

end Bundles

/-! ### The packed parent supplying all colours -/

section Main

open Round Depth

variable {l Lx g k M q h j Rb nA s : ℕ}

/-- **The supply's pending states on the bundled slots are the colours' six pending states.** -/
lemma liftOp_slots_prod {H : ℕ}
    (tabs : Fin H → Bits (Fin (Lx + g + k)) → Bits (Fin (hiA h j (bexp l))) →
      Bits (Fin (loA h j (bexp l))) → Bits (Fin (KL l)))
    (tab : Fin s → Bits (Fin (Lx + g + k)) → Bits (Fin (hiA h j (bexp l))) →
      Bits (Fin (loA h j (bexp l))) → Bits (Fin (KL l)))
    (tr : Fin s → Bool → Fin H) (htab : ∀ i b, tabs (tr i b) = tab i) (cs : List (Fin s)) :
    liftOp (Sum.inl : _ → PFWA Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA H)
        (((cs.flatMap fun i => slotsB (tr i)).map fun cd =>
          (pWA Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l)) (loA h j (bexp l)) Rb nA
            H).pendC (XorLk.Wires.lkF (tabs cd.1))
            (cLA Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l)) (loA h j (bexp l)) Rb nA H)
            cd).prod) =
      (cs.map (sixL M q Rb nA tr tab)).prod := by
  induction cs with
  | nil => simp [liftOp_one Sum.inl_injective]
  | cons i cs ih =>
    have e : liftOp (Sum.inl : _ → PFWA Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb nA H)
        (((slotsB (tr i)).map fun cd =>
          (pWA Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l)) (loA h j (bexp l)) Rb nA
            H).pendC (XorLk.Wires.lkF (tabs cd.1))
            (cLA Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l)) (loA h j (bexp l)) Rb nA H)
            cd).prod) = sixL M q Rb nA tr tab i := by
      simp only [slotsB, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, htab]
      unfold sixL Wires.sixT
      rfl
    rw [List.flatMap_cons, List.map_append, List.prod_append, liftOp_mul Sum.inl_injective, ih, e,
      List.map_cons, List.prod_cons]

variable (l h j M q Rb) in
/-- **One packed parent supplying all `s` colours of an invocation**: the compact packed supply
with `2 s` triples, the decoder of the call label into the shared indicator workspace, the
colours in order (colour `i` on the triples `2i` and `2i + 1`), and the decoder reversed. -/
noncomputable def fedAllC (t : Fin s → Fin h → Bool)
    (tab : Fin s → Bits (Fin (Lx + g + k)) → Bits (Fin (hiA h j (bexp l))) →
      Bits (Fin (loA h j (bexp l))) → Bits (Fin (KL l)))
    (encG : Bits (Fin g) ≃ Fin M) (enc : Bits (Fin k) ≃ Fin q × Fin q)
    (m' : Fin M → Fin (nEv q (2 * s)) → Fin Rb × Fin Rb) (rt : Router Rb (nEv q (2 * s))) :
    Circ (PFWA Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb (BatchW.ancN rt.k Rb) (2 * s)) :=
  ((pSupA (tabB tab) encG enc m' rt).map Sum.inl).seq
    ((Circ.ofList (fDecA Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb (BatchW.ancN rt.k Rb)
      (2 * s))).seq
      ((chainC M q Rb (BatchW.ancN rt.k Rb) (trB s) t tab (List.finRange s)).seq
        (Circ.ofList (fDecA Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb (BatchW.ancN rt.k Rb)
          (2 * s)).reverse)))

/-- **The records of one packed parent supplying all colours of an invocation.** On inputs with
clean routing work, stored registers, entry and group indicators, parent register, both
correction workspaces and bank scratch, clean computed registers and modes and good calls for
every colour, and otherwise arbitrary, the circuit takes the parent's pending state to the
product of the `s` colour operations (colour `0` first), with the records
`teleWeights (R w + 6 s w)`: the packed parent is charged once per invocation and each of the
`6 s` slots once. -/
theorem records_fedAll (F : SeedFamily l) (hl : 4095 ≤ l) (t : Fin s → Fin h → Bool)
    (tab : Fin s → Bits (Fin (Lx + g + k)) → Bits (Fin (hiA h j (bexp l))) →
      Bits (Fin (loA h j (bexp l))) → Bits (Fin (KL l)))
    (encG : Bits (Fin g) ≃ Fin M) (enc : Bits (Fin k) ≃ Fin q × Fin q)
    (m' : Fin M → Fin (nEv q (2 * s)) → Fin Rb × Fin Rb) (hm : IsBank m')
    (rt : Router Rb (nEv q (2 * s))) (hrt : BatchW.Tests m' rt)
    {Kc : Type*} [Fintype Kc] [DecidableEq Kc]
    {E₀ : Matrix (Bits (PFWA Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb (BatchW.ancN rt.k Rb)
      (2 * s))) Kc ℂ}
    (hE : ∀ z k', E₀ z k' ≠ 0 →
      ((pWA Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l)) (loA h j (bexp l)) Rb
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
          (loA h j (bexp l)) Rb (BatchW.ancN rt.k Rb) (2 * s))) ∧
      ((∀ a, z (Sum.inl (cEA Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l))
          (loA h j (bexp l)) Rb (BatchW.ancN rt.k Rb) (2 * s) a)) = false) ∧
        z (Sum.inl (cTA Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l))
          (loA h j (bexp l)) Rb (BatchW.ancN rt.k Rb) (2 * s))) = false) ∧
      ∀ i, CleanA (z ∘ pfCA Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb (BatchW.ancN rt.k Rb)
          (2 * s) (trB s i)) ∧
        ∀ d, Good (z ∘ pfCA Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb (BatchW.ancN rt.k Rb)
          (2 * s) (trB s i) ∘ callC (n1 := 23) (n2 := 2 * h) (n3 := nW h j (gridExp l)) d)) :
    RecordsAre (fedAllC l M q h j Rb t tab encG enc m' rt)
      (liftOp Sum.inl (selQ (pWA Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l))
          (loA h j (bexp l)) Rb (BatchW.ancN rt.k Rb) (2 * s)).labX
          (pRA Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l)) (loA h j (bexp l)) Rb
            (BatchW.ancN rt.k Rb) (2 * s))
          (packedQ (wd_pos (hiA h j (bexp l)) (loA h j (bexp l)) (KL l)) (pGrpA (tabB tab) encG enc)
            m') *
        Circ.listOp (Circ.hReg (pRA Lx g k M q (bexp l) (gridExp l) (KL l) (hiA h j (bexp l))
          (loA h j (bexp l)) Rb (BatchW.ancN rt.k Rb) (2 * s)))) * E₀)
      (((List.finRange s).map (colJ M q Rb (BatchW.ancN rt.k Rb) F hl (trB s) t tab)).reverse.prod *
        E₀)
      1 (teleWeights (Rb * LeafCall.wd (hiA h j (bexp l)) (loA h j (bexp l)) (KL l) +
        6 * LeafCall.wd (hiA h j (bexp l)) (loA h j (bexp l)) (KL l) * s)) := by
  have hinj : ∀ i, Function.Injective (trB s i) := fun i b b' hb => (trB_inj i b i b' hb).2
  have h1 := RecordsAre.map_of Sum.inl_injective
    (fun E' hE' => records_pSupA (bexp := bexp l) (m := gridExp l) (tabB tab) encG enc m' hm rt hrt
      (lB_perm s) (E := E') hE') E₀ (fun z k' hz => (hE z k' hz).1)
  rw [lB, liftOp_slots_prod (tabB tab) tab (trB s) (fun i b => tabB_trB tab i b)] at h1
  have h2 := records_around fDec_classicalA
    (chainC M q Rb (BatchW.ancN rt.k Rb) (trB s) t tab (List.finRange s))
    (Cond := fun z => ∀ i ∈ List.finRange s, AdmC (GoodInd labW eInd tInd)
      (z ∘ pfCA Lx g k M q (bexp l) (gridExp l) (KL l) h j Rb (BatchW.ancN rt.k Rb) (2 * s)
        (trB s i)))
    (Commute.list_prod_right _ _ fun X hX => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hX
      exact comm_fDec_sixTA (tab i) (trB s i)).eq
    (Commute.list_prod_right _ _ fun X hX => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hX)
      unfold colJ colT
      exact comm_fDec_selA (hinj i) _)
    (fun z hz i _ => cond_fDecA (hinj i) z hz.1.1 hz.1.2 (hz.2 i).1 (hz.2 i).2)
    (fun E hE' => records_chain F hl (trB s) trB_inj t tab (List.finRange s)
      (List.nodup_finRange s) E hE')
    (fun z k' hz => (hE z k' hz).2)
  have h3 := h1.seq h2
  rw [teleWeights_seq, Matrix.one_mul, List.length_finRange] at h3
  exact h3

end Main

end Colour

end Graded
