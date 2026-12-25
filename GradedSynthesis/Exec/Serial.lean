import GradedSynthesis.Desc.Lang
import GradedSynthesis.Exec.Cnt

/-!
# Writing the description

The serialisation of an emitted description, and its length.

* `prune D`: the description without its empty items (empty gate lists, and teleportations of no
  qubits without corrections, which are the empty circuit: `tele_zero_circ`); **`prune_circ`**,
  **`pruneD_circ`**: pruning does not change the decoded circuit; `pruneD_size_le`.
* The format: a gate is a 4-bit opcode and three wire fields of `B` bits (`gateBits`); a
  correction rule is its gates and polynomials (`formBits`, record indices of `size m + 1` bits);
  a teleportation is its header, its `3m` wire fields and its rule; every list element carries a
  continuation bit and every node a 2-bit tag. `descBits B D` is the length of the
  serialisation of `D`.
* **`descBits_le`**: `descBits B D ≤ (9 + 3B + 2 size S) (nodes D + size D)` when `size D ≤ S`;
  **`pruned_nodes_le`**: a pruned description has `nodes + 1 ≤ 2 size`; **`descBits_pruneD_le`**:
  the serialisation of the pruned description has at most `3 (9 + 3B + 2 size S) S + 2` bits.
-/

set_option linter.unusedSectionVars false

namespace Graded

namespace Exec

variable {ι : Type*} [DecidableEq ι]

lemma circ_seq_stop (c : Circ ι) : c.seq Circ.stop = c := by
  induction c with
  | stop => rfl
  | gate g c ih => simp [Circ.seq, ih]
  | meas i c₀ c₁ ih₀ ih₁ => simp [Circ.seq, ih₀, ih₁]

/-- A teleportation of no qubits without corrections is the empty circuit. -/
lemma tele_zero_circ (a r o : Fin 0 → ι) :
    (Desc.tele 0 a r o ([] : List (CGate ι (Fin 0 ⊕ Fin 0)))).circ = Circ.stop := by
  simp [Desc.circ, Circ.teleport, Circ.bellMeasure, Circ.cxReg, Circ.hReg, Circ.moveReg, selG,
    Circ.ofList, Circ.measRegReset, Circ.hLayer]
  rfl

/-- **The description without its empty items** (`none` if nothing remains). -/
def prune : Desc ι → Option (Desc ι)
  | .gates l => if l.isEmpty then none else some (.gates l)
  | .tele m a r o cs => if m = 0 ∧ cs.isEmpty then none else some (.tele m a r o cs)
  | .seq D₁ D₂ =>
    match prune D₁, prune D₂ with
    | none, x => x
    | some a, none => some a
    | some a, some b => some (.seq a b)

/-- **Pruning does not change the decoded circuit.** -/
theorem prune_circ : ∀ D : Desc ι, ((prune D).map Desc.circ).getD Circ.stop = D.circ
  | .gates l => by
    cases l with
    | nil => simp [prune, Desc.circ, Circ.ofList]
    | cons g l => simp [prune]
  | .tele m a r o cs => by
    by_cases h : m = 0 ∧ cs.isEmpty
    · obtain ⟨rfl, hc⟩ := h
      have hc' : cs = [] := List.isEmpty_iff.1 hc
      subst hc'
      simp only [prune, List.isEmpty_nil, and_self, if_true, Option.map_none, Option.getD_none]
      exact (tele_zero_circ a r o).symm
    · simp only [prune, if_neg h, Option.map_some, Option.getD_some]
  | .seq D₁ D₂ => by
    have h1 := prune_circ D₁
    have h2 := prune_circ D₂
    simp only [prune, Desc.circ]
    rcases e1 : prune D₁ with _ | a <;> rcases e2 : prune D₂ with _ | b <;>
      simp only [e1, e2, Option.map_none, Option.map_some, Option.getD_none,
        Option.getD_some] at h1 h2 ⊢
    · rw [← h1, ← h2]; rfl
    · rw [← h1, ← h2]; rfl
    · rw [← h1, ← h2, circ_seq_stop]
    · rw [Desc.circ, h1, h2]

/-- The pruned description (an empty gate list if nothing remains). -/
def pruneD (D : Desc ι) : Desc ι := (prune D).getD (.gates [])

/-- **The pruned description decodes to the same circuit.** -/
theorem pruneD_circ (D : Desc ι) : (pruneD D).circ = D.circ := by
  have h := prune_circ D
  unfold pruneD
  rcases e : prune D with _ | E
  · rw [e] at h; simp only [Option.map_none, Option.getD_none] at h
    simp only [Option.getD_none, Desc.circ, Circ.ofList, h]
  · rw [e] at h; simpa using h

lemma prune_size_le : ∀ D : Desc ι, ∀ E, prune D = some E → E.size ≤ D.size
  | .gates l, E, h => by
    simp only [prune] at h; split_ifs at h; cases h; exact le_rfl
  | .tele m a r o cs, E, h => by
    simp only [prune] at h; split_ifs at h; cases h; exact le_rfl
  | .seq D₁ D₂, E, h => by
    simp only [prune] at h
    have h1 := prune_size_le D₁
    have h2 := prune_size_le D₂
    rcases e1 : prune D₁ with _ | a <;> rcases e2 : prune D₂ with _ | b <;>
      simp only [e1, e2] at h
    · cases h
    · cases h; have := h2 _ e2; simp only [Desc.size]; omega
    · cases h; have := h1 _ e1; simp only [Desc.size]; omega
    · cases h; have := h1 _ e1; have := h2 _ e2; simp only [Desc.size]; omega

lemma pruneD_size_le (D : Desc ι) : (pruneD D).size ≤ D.size := by
  unfold pruneD
  rcases e : prune D with _ | E
  · simp [Desc.size]
  · exact prune_size_le D E e

/-! ### Nodes of a pruned description -/

/-- The number of nodes of a description. -/
def nodes : Desc ι → ℕ
  | .gates _ => 1
  | .tele _ _ _ _ _ => 1
  | .seq D₁ D₂ => nodes D₁ + nodes D₂ + 1

/-- A description without empty items. -/
def Pruned : Desc ι → Prop
  | .gates l => l ≠ []
  | .tele m _ _ _ cs => ¬ (m = 0 ∧ cs = [])
  | .seq D₁ D₂ => Pruned D₁ ∧ Pruned D₂

lemma prune_pruned : ∀ D : Desc ι, ∀ E, prune D = some E → Pruned E
  | .gates l, E, h => by
    simp only [prune] at h; split_ifs at h with hl; cases h
    simpa [Pruned, List.isEmpty_iff] using hl
  | .tele m a r o cs, E, h => by
    simp only [prune] at h; split_ifs at h with hl; cases h
    simpa [Pruned, List.isEmpty_iff] using hl
  | .seq D₁ D₂, E, h => by
    simp only [prune] at h
    rcases e1 : prune D₁ with _ | a <;> rcases e2 : prune D₂ with _ | b <;>
      simp only [e1, e2] at h
    · cases h
    · cases h; exact prune_pruned D₂ _ e2
    · cases h; exact prune_pruned D₁ _ e1
    · cases h; exact ⟨prune_pruned D₁ _ e1, prune_pruned D₂ _ e2⟩

/-- **A pruned description has `nodes + 1 ≤ 2 size`.** -/
lemma pruned_nodes_le : ∀ E : Desc ι, Pruned E → nodes E + 1 ≤ 2 * E.size
  | .gates l, h => by
    have : l.length ≠ 0 := by simpa [Pruned, List.length_eq_zero_iff] using h
    simp only [nodes, Desc.size]; omega
  | .tele m a r o cs, h => by
    simp only [Pruned, not_and] at h
    simp only [nodes, Desc.size]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have hcs := h rfl
      obtain ⟨c, cs', rfl⟩ := List.exists_cons_of_ne_nil hcs
      simp only [csize, List.map_cons, List.sum_cons]
      omega
    · omega
  | .seq D₁ D₂, h => by
    have h1 := pruned_nodes_le D₁ h.1
    have h2 := pruned_nodes_le D₂ h.2
    simp only [nodes, Desc.size]; omega

/-! ### The length of the serialisation -/

/-- The bits of one gate: a 4-bit opcode and three wire fields of `B` bits. -/
def gateBits (B : ℕ) : ℕ := 4 + 3 * B

/-- The bits of a correction polynomial over records of `rb` bits. -/
def formBits {R : Type*} (rb : ℕ) (f : Form R) : ℕ :=
  2 + (rb + 1) * f.lin.length + (2 * rb + 1) * f.quad.length

/-- **The length of the serialisation of a description**, with wire fields of `B` bits. -/
def descBits (B : ℕ) : Desc ι → ℕ
  | .gates l => 2 + l.length * (1 + gateBits B)
  | .tele m _ _ _ cs => 2 + 2 * (Nat.size m + 1) + 3 * m * B +
      (cs.map fun c => 1 + gateBits B + formBits (Nat.size m + 1) c.1).sum
  | .seq D₁ D₂ => 2 + descBits B D₁ + descBits B D₂

lemma formBits_le {R : Type*} (rb : ℕ) (f : Form R) : formBits rb f ≤ (2 * rb + 2) * f.size := by
  unfold formBits Form.size
  nlinarith

lemma cs_bits_le {R : Type*} (B rb : ℕ) (cs : List (CGate ι R)) :
    (cs.map fun c => 1 + gateBits B + formBits rb c.1).sum ≤ (7 + 3 * B + 2 * rb) * csize cs := by
  induction cs with
  | nil => simp [csize]
  | cons c cs ih =>
    simp only [List.map_cons, List.sum_cons, csize] at ih ⊢
    have := formBits_le rb c.1
    have hg : gateBits B = 4 + 3 * B := rfl
    rw [hg] at ih ⊢
    nlinarith [this, ih, Nat.zero_le c.1.size, Nat.zero_le B, Nat.zero_le rb]

/-- **The serialisation is linear in the size** (with the nodes), for wire fields of `B` bits and
any bound `S` on the size. -/
theorem descBits_le (B S : ℕ) : ∀ D : Desc ι, D.size ≤ S →
    descBits B D ≤ (9 + 3 * B + 2 * Nat.size S) * (nodes D + D.size)
  | .gates l, _ => by
    simp only [descBits, nodes, Desc.size, gateBits]
    nlinarith
  | .tele m a r o cs, h => by
    simp only [Desc.size] at h
    have hm : Nat.size m ≤ Nat.size S := Nat.size_le_size (by omega)
    have hcs := cs_bits_le B (Nat.size m + 1) cs
    simp only [descBits, nodes, Desc.size]
    have e1 : (7 + 3 * B + 2 * (Nat.size m + 1)) * csize cs ≤
        (9 + 3 * B + 2 * Nat.size S) * csize cs := Nat.mul_le_mul_right _ (by omega)
    have e2 : 3 * m * B ≤ (9 + 3 * B + 2 * Nat.size S) * (3 * m) := by nlinarith
    nlinarith
  | .seq D₁ D₂, h => by
    simp only [Desc.size] at h
    have h1 := descBits_le B S D₁ (by omega)
    have h2 := descBits_le B S D₂ (by omega)
    simp only [descBits, nodes, Desc.size]
    nlinarith

/-- **The serialisation of the pruned description** has at most `3 (9 + 3B + 2 size S) S + 2`
bits when the description has size at most `S`. -/
theorem descBits_pruneD_le (B S : ℕ) (D : Desc ι) (hS : D.size ≤ S) :
    descBits B (pruneD D) ≤ 3 * (9 + 3 * B + 2 * Nat.size S) * S + 2 := by
  have hsz := pruneD_size_le D
  have hb := descBits_le B S (pruneD D) (le_trans hsz hS)
  unfold pruneD at hb hsz ⊢
  rcases e : prune D with _ | E
  · simp only [Option.getD_none, descBits, List.length_nil, zero_mul, add_zero]
    omega
  · simp only [e, Option.getD_some] at hb hsz ⊢
    have hp := pruned_nodes_le E (prune_pruned D E e)
    have : nodes E + E.size ≤ 3 * S := by omega
    calc descBits B E ≤ (9 + 3 * B + 2 * Nat.size S) * (nodes E + E.size) := hb
      _ ≤ (9 + 3 * B + 2 * Nat.size S) * (3 * S) := Nat.mul_le_mul_left _ this
      _ = 3 * (9 + 3 * B + 2 * Nat.size S) * S := by ring
      _ ≤ _ := Nat.le_add_right _ _

end Exec

end Graded
