import GradedSynthesis.Semantics.PhaseFeedCtl

/-!
# Coherent application of a phase operation (Lemma 6.1)

The last sentence of Lemma 6.1: given a product of phase states for each value of the preserved
label `x`, one can consume any one of them while preserving the others.

* `phaseState lab r F`: the coherent preparation `|x⟩ ↦ |x⟩|φ_{F_x}⟩` on the register `r`;
* `controlled_application`: the controlled consumption of the `j`-th of `m` phase states. On every
  outcome it applies `2^{-w} Σ_{x,e} |x, e⟩⟨x, e| ⊗ D_{F_x}^e`, and the other states remain.
-/

open Matrix

namespace Graded.Paper.PhaseStates

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {L w : ℕ}

/-- **The coherent preparation `|x⟩ ↦ |x⟩|φ_{F_x}⟩`** of a phase state on the `2w` qubits `r`, for
the label `x` on the qubits `lab`: Hadamard gates, then the phase operation `D_{F_x}`. -/
noncomputable def phaseState (lab : Fin L → ι) (r : Fin (w + w) → ι)
    (F : Bits (Fin L) → Matrix (Fin w) (Fin w) (ZMod 2)) : Op ι :=
  selQ lab r (fun x => Parity.blockQ (F x)) * Circ.listOp (Circ.hReg r)

/-- A diagonal operator that does not read the qubits `r` commutes with the preparation on `r`. -/
lemma comm_diag_phaseState {lab : Fin L → ι} {r : Fin (w + w) → ι} (hr : Function.Injective r)
    (F : Bits (Fin L) → Matrix (Fin w) (Fin w) (ZMod 2)) {θ : Bits ι → ℂ}
    (hθ : Parity.Indep (fun v => ∃ i, r i = v) θ) :
    Commute (mono id θ : Op ι) (phaseState lab r F) := by
  unfold phaseState selQ
  exact Commute.mul_right (mono_id_mul_comm _ _) (mono_id_comm_hReg hr θ hθ)

/-- Preparations on disjoint registers commute. -/
lemma comm_phaseState {w' : ℕ} {lab : Fin L → ι} {r : Fin (w + w) → ι} {r' : Fin (w' + w') → ι}
    (hr : Function.Injective r) (hr' : Function.Injective r') (hd : ∀ i j, r i ≠ r' j)
    (hl : ∀ i j, lab i ≠ r j) (hl' : ∀ i j, lab i ≠ r' j)
    (F : Bits (Fin L) → Matrix (Fin w) (Fin w) (ZMod 2))
    (F' : Bits (Fin L) → Matrix (Fin w') (Fin w') (ZMod 2)) :
    Commute (phaseState lab r F) (phaseState lab r' F') := by
  have h₁ : Commute (selQ lab r fun x => Parity.blockQ (F x)) (phaseState lab r' F') := by
    unfold selQ
    refine comm_diag_phaseState hr' F' fun z z' h => ?_
    have e₁ : z ∘ lab = z' ∘ lab := funext fun i => h _ fun ⟨j, e⟩ => hl' i j e.symm
    have e₂ : z ∘ r = z' ∘ r := funext fun i => h _ fun ⟨j, e⟩ => hd i j e.symm
    rw [e₁, e₂]
  have h₂ : Commute (Circ.listOp (Circ.hReg r)) (phaseState lab r' F') := by
    unfold phaseState selQ
    refine Commute.mul_right (Commute.symm (mono_id_comm_hReg hr _ fun z z' h => ?_)) ?_
    · have e₁ : z ∘ lab = z' ∘ lab := funext fun i => h _ fun ⟨j, e⟩ => hl i j e.symm
      have e₂ : z ∘ r' = z' ∘ r' := funext fun i => h _ fun ⟨j, e⟩ => hd j i e
      rw [e₁, e₂]
    · exact Parity.listOp_comm_of_disjoint (Parity.frame_hReg r) (Parity.frame_hReg r')
        fun v ⟨i, e⟩ ⟨j, e'⟩ => hd i j (e.trans e'.symm)
  unfold phaseState at h₁ h₂ ⊢
  exact h₁.mul_left h₂

/-- **Lemma 6.1 with several phase states.** Let `m` phase states `|φ_{F_{i,x}}⟩` be prepared
for the preserved label `x` on disjoint registers `r i`. For every `j`, the controlled consumption
of the `j`-th state applies `D_{F_{j,x}}` controlled by the qubit `en` to the registers `(a, b)` on
each of the `2^{2w}` outcomes, with the same factor `2^{-w}` for every label and every value of the
control. The other phase states are preserved, and `r j` and the temporary register `c` are
returned to `|0⟩`. The correction `corr` may be any circuit that is valid under a condition `G`
on the remaining qubits, for example the lookup of the `2w + 1` correction bits in
`RecordsAre.feedCtl`. -/
theorem controlled_application {m : ℕ} {w : Fin m → ℕ} {lab : Fin L → ι}
    {r : ∀ i, Fin (w i + w i) → ι} (F : ∀ i, Bits (Fin L) → Matrix (Fin (w i)) (Fin (w i)) (ZMod 2))
    (j : Fin m) {en : ι} {a b c : Fin (w j) → ι} (W : FeedCtlWires en a b c (r j) lab)
    -- the registers of the phase states are disjoint from each other and from all other qubits
    (hr : ∀ i, Function.Injective (r i)) (hd : ∀ i i', i ≠ i' → ∀ x y, r i x ≠ r i' y)
    (hl : ∀ i x y, lab x ≠ r i y)
    (ho : ∀ i, i ≠ j → ∀ y, en ≠ r i y ∧ ∀ x, a x ≠ r i y ∧ b x ≠ r i y ∧ c x ≠ r i y)
    -- the correction
    {corr : Bits (Fin (w j + w j)) → List (Gate ι)} {G : Bits ι → Prop}
    (hc : CorrValid corr lab (Fin.append c b) (fun x => Parity.blockQ (F j x)) G)
    (hG : ∀ z y, G z → G (regSet c y z))
    (hG' : ∀ i, i ≠ j → Parity.Indep (fun v => ∃ y, r i y = v) G)
    {K : Type*} [Fintype K] [DecidableEq K] {E : Matrix (Bits ι) K ℂ}
    (hE : ∀ z k, E z k ≠ 0 → z ∘ r j = bzero ∧ z ∘ c = bzero ∧ G z) :
    RecordsAre (Circ.feedCtlWith en a b c (r j) corr)
      (((List.finRange m).map fun i => phaseState lab (r i) (F i)).prod * E)
      ((((List.finRange m).erase j).map fun i => phaseState lab (r i) (F i)).prod *
        (ctlPhase lab en a b (F j) * E)) 1 (teleWeights (w j)) := by
  set X := fun i => phaseState lab (r i) (F i)
  set R := (((List.finRange m).erase j).map X).prod
  have hne : ∀ i ∈ (List.finRange m).erase j, i ≠ j := fun i hi =>
    ((List.nodup_finRange m).mem_erase_iff.1 hi).1
  have hX : ∀ i i', i ≠ i' → Commute (X i) (X i') := fun i i' h =>
    comm_phaseState (hr i) (hr i') (hd i i' h) (hl i) (hl i') _ _
  -- the `j`-th state comes first
  have e₁ : ((List.finRange m).map X).prod = X j * R := by
    rw [((List.perm_cons_erase (List.mem_finRange j)).map X).prod_eq' ?_, List.map_cons,
      List.prod_cons]
    exact List.pairwise_map.2 ((List.nodup_finRange m).imp fun h => hX _ _ h)
  -- the other states commute with the controlled phase operation
  have e₂ : ctlPhase lab en a b (F j) * R = R * ctlPhase lab en a b (F j) := by
    refine Commute.list_prod_right _ _ fun Y hY => ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hY
    refine comm_diag_phaseState (hr i) (F i) fun z z' h => ?_
    have ho := ho i (hne i hi)
    have h₁ : z en = z' en := h _ fun ⟨y, e⟩ => (ho y).1 e.symm
    have h₂ : z ∘ lab = z' ∘ lab := funext fun x => h _ fun ⟨y, e⟩ => hl i x y e.symm
    have h₃ : z ∘ a = z' ∘ a := funext fun x => h _ fun ⟨y, e⟩ => ((ho y).2 x).1 e.symm
    have h₄ : z ∘ b = z' ∘ b := funext fun x => h _ fun ⟨y, e⟩ => ((ho y).2 x).2.1 e.symm
    simp only [h₁, h₂, h₃, h₄]
  -- and they keep the condition on the input
  have hR : ∀ l : List (Fin m), (∀ i ∈ l, i ≠ j) → ∀ z k, ((l.map X).prod * E) z k ≠ 0 →
      z ∘ r j = bzero ∧ z ∘ c = bzero ∧ G z := by
    intro l
    induction l with
    | nil => simpa using hE
    | cons i l ih =>
      intro hi
      have hij := hi i List.mem_cons_self
      rw [List.map_cons, List.prod_cons, Matrix.mul_assoc]
      change ∀ z k, (phaseState lab (r i) (F i) * ((l.map X).prod * E)) z k ≠ 0 → _
      rw [phaseState, Matrix.mul_assoc]
      refine Parity.supp_mono_id_mul (Parity.supp_listOp_mul (Parity.frame_hReg (r i))
        (fun z z' h => ?_) (ih fun i' h' => hi i' (List.mem_cons_of_mem _ h')))
      have h₁ : z ∘ r j = z' ∘ r j := funext fun x => h _ fun ⟨y, e⟩ => hd i j hij y x e
      have h₂ : z ∘ c = z' ∘ c := funext fun x => h _ fun ⟨y, e⟩ =>
        ((ho i hij y).2 x).2.2 e.symm
      rw [h₁, h₂, hG' i hij z z' h]
  rw [e₁, Matrix.mul_assoc, ← Matrix.mul_assoc R, ← e₂, Matrix.mul_assoc]
  exact RecordsAre.feedCtlWith W (F j) hc hG (hR _ hne)

end Graded.Paper.PhaseStates
